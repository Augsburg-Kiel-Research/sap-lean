/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeShadowOrder
public import SAP.QuantitativeTimePickPool

@[expose] public section

/-! Constructing, ordering and projecting original and support tasks. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000


local instance (D : Source) : Fintype (ShadowOrd D) :=
  inferInstanceAs (Fintype (Label D.Label))

abbrev shadow (D : Source) : Source where
  Label := ShadowOrd D
  X := extend D.X
  ids := univ.sort (· ≤ ·)
  nodup := sort_nodup _ _
  all _ := (mem_sort _).mpr (mem_univ _)

private theorem atIndex (D : Source) (i : D.Label) :
    D.ids[D.index i]'(D.index_lt i) = i :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.all i))

theorem shadowOrder (D : Source) :
    sortOrder (shadow D) = inferInstanceAs (LinearOrder (ShadowOrd D)) := by
  apply LinearOrder.ext
  intro i j
  change (shadow D).index i ≤ (shadow D).index j ↔ @LE.le (ShadowOrd D) _ i j
  have monotone (a b : ShadowOrd D) (h : (shadow D).index a < (shadow D).index b) : a ≤ b := by
    have hc : (shadow D).ids.Pairwise (@LE.le (ShadowOrd D) _) := pairwise_sort _ _
    have hg := List.pairwise_iff_getElem.mp hc _ _ ((shadow D).index_lt a)
      ((shadow D).index_lt b) h
    rw [atIndex,atIndex] at hg
    exact hg
  constructor
  · intro h
    rcases h.eq_or_lt with he|hl
    · exact ((shadow D).index.injective he).le
    exact monotone _ _ hl
  · intro h
    by_contra! hh
    exact hh.ne (congrArg (shadow D).index (le_antisymm (monotone _ _ hh) h))

abbrev HasShadow (e : Ω → R) (D : Ω → Source) (i : ∀ x, ShadowOrd (D x)) :=
  Runs e (fun x => shadowRecord (D x) (i x))

theorem shadowAll (h : HasInput e D) :
    HasSet e (fun x => shadowRecord (D x)) (fun _ => univ) := by
  have first := HasSet.image (allJobs h) (b := fun x => shadowRecord (D x))
    (fun _ => original) ((Runs.const 0).pair (Jobs.item.pair (.const [])))
  have rest := HasSet.image (HasSet.pairs (allJobs h) (names h)) (b := fun x => shadowRecord (D x))
    (fun _ p => extra (toLex p)) ((Runs.const 1).pair HasSet.item)
  apply (HasSet.union first rest).congr
  intro x
  apply congrArg (pack _)
  apply eq_univ_of_forall
  intro i
  rcases Rows.Shadow.cases i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  apply mem_union_right
  obtain ⟨⟨j,k⟩,rfl⟩ := toLex.surjective j
  refine mem_image.mpr ⟨(j,k),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩
  cases k <;> simp [Path.Board.names]

theorem shadowList (h : HasInput e D) :
    Scan e (fun x => (shadow (D x)).ids) (fun x => shadowRecord (D x)) :=
  (sortShadow D e).sorted (shadowAll h)

end Low

end SAP.Runtime
