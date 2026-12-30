/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceFiltered

@[expose] public section

/-! Profit needed from the marked recursion at a single shift. -/
namespace SAP.Quantitative.Price
open Finset
open Cutoff (e n)
noncomputable section
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (V : Plan) (y : ι → ℝ)
    (D : ι → Bool) (a : Bool) (U : Finset ι) (r t : ℕ)

def bench :=
  let Q := filtered P V y a U r
  P.X.value Q.H + P.X.value Q.M/2 + P.X.value Q.I + P.X.value (keeps P V y D a U r t)
def cost := P.X.value (ordinary P V y D a U r) + P.X.value (old P V y D r) +
  P.X.value (transition P V y D a r)

theorem weight_union (A B : Finset ι) :
    P.X.value (A ∪ B) ≤ P.X.value A + P.X.value B := by
  have he : P.X.value (A ∪ B) + P.X.value (A ∩ B) = P.X.value A + P.X.value B :=
    sum_union_inter
  exact (le_add_of_nonneg_right (P.X.value_nonneg _)).trans he.le

theorem weight_del (A B : Finset ι) :
    P.X.value A ≤ P.X.value (A \ B) + P.X.value B :=
  (P.X.value_mono (show A ⊆ (A \ B) ∪ B from fun i hi => by
    by_cases h : i ∈ B
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans (weight_union P _ _)

theorem bill (h : U ⊆ (graph P y D V.δ).left a) :
    P.rowA + P.X.value (marks P V y a U r) ≤
      bench P V y D a U r t + cost P V y D a U r + P.X.value (eliminated P V y a U r t) ∧
    bench P V y D a U r t ≤ P.X.value P.s := by
  let Q := filtered P V y a U r
  let W := near P V y a U r
  let O := omitNames P V y D a U r
  let E := eliminated P V y a U r t
  obtain ⟨sub,hh,hr,hm,hn⟩ := base h r
  have hb : P.X.value O ≤ cost P V y D a U r :=
    (weight_union P _ _).trans (add_le_add_left (weight_union P _ _) _)
  have he : P.X.value Q.I + P.X.value W = P.X.value P.small := by
    have e : Q.small = P.small := by rw [Classes.small,hr]; rfl
    rw [← e,show W = Q.near from hn.symm,add_comm]
    exact Q.near_far
  have hl : P.X.value (keeps P V y D a U r t) ≤ P.X.value W :=
    P.X.value_mono (sdiff_subset.trans sdiff_subset)
  have hs : P.X.value Q.H + P.X.value Q.M + P.X.value P.small = P.X.value Q.s := by
    have e : Q.small = P.small := by rw [Classes.small,hr]; rfl
    rw [← e,add_assoc]
    exact (congrArg (P.X.value Q.H + ·) Q.med_small).trans Q.tall_rest
  constructor
  · have eq : P.X.value (marks P V y a U r) = P.X.value Q.H := congrArg _ hh.symm
    have eq' : P.X.value P.M = P.X.value Q.M := congrArg _ hm.symm
    change P.rowA + _ ≤ P.X.value Q.H + P.X.value Q.M/2 + P.X.value Q.I +
      P.X.value ((W \ O) \ E) + cost P V y D a U r + P.X.value E
    unfold Classes.rowA
    linarith only [he,hb,weight_del P W O,weight_del P (W \ O) E,eq,eq']
  · have hq : P.X.value Q.s ≤ P.X.value P.s := P.X.value_mono sub
    change P.X.value Q.H + P.X.value Q.M/2 + P.X.value Q.I + _ ≤ _
    linarith only [hq,hs,hl,he,P.X.value_nonneg Q.M]
end
end SAP.Quantitative.Price
