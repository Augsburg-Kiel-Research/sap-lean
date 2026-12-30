/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepCompose

@[expose] public section

/-! Contiguous inclusive windows are represented by their half-open cuts. Joining windows concatenates exactly their slot lists. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


def dates (m l v : ℕ) := (List.finRange m).filter fun t => decide (l ≤ t.val ∧ t.val < v)

omit [DecidableEq ι] in
theorem dates_mem {t : Fin m} : t ∈ dates m l v ↔ l ≤ t.val ∧ t.val < v := by
  simp [dates]

theorem dates_empty (m l : ℕ) : dates m l l = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro t ht
  exact (dates_mem.mp ht).2.not_ge (dates_mem.mp ht).1

theorem dates_nonempty (hm : v ≤ m) (hl : l < v) : dates m l v ≠ [] :=
  List.ne_nil_of_mem ((dates_mem (l := l) (v := v) (t := ⟨l,hl.trans_le hm⟩)).mpr ⟨le_rfl,hl⟩)

theorem dates_append (m : ℕ) (hl : l ≤ s) (hu : s ≤ v) :
    dates m l s ++ dates m s v = dates m l v := by
  have split (p : Fin m → Bool) (ts : List (Fin m)) (hh : ts.Pairwise (· < ·)) :
      ts.filter (fun t => p t && decide (t.val < s)) ++
      ts.filter (fun t => p t && decide (s ≤ t.val)) = ts.filter p := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨ht,hh⟩ := List.pairwise_cons.mp hh
      specialize ih hh
      rcases lt_or_ge t.val s with he|he
      · cases hp : p t <;> simp only [List.filter_cons,hp,decide_eq_true he,
          decide_eq_false he.not_ge,Bool.false_and,Bool.true_and,Bool.false_eq_true,
          ite_true,ite_false,List.cons_append,ih]
      have he' : ts.filter (fun t => p t && decide (t.val < s)) = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr ?_
        intro i hi
        obtain ⟨hi,hp⟩ := List.mem_filter.mp hi
        exact (he.trans (ht _ hi).le).not_gt (of_decide_eq_true ((Bool.and_eq_true _ _).mp hp).2)
      rw [he',List.nil_append] at ih
      cases hp : p t <;> simp [hp,he,he.not_gt,he',ih]
  let p : Fin m → Bool := fun t => decide (l ≤ t.val ∧ t.val < v)
  have he : (fun t : Fin m => decide (l ≤ t.val ∧ t.val < s)) =
      (fun t => p t && decide (t.val < s)) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  have he' : (fun t : Fin m => decide (s ≤ t.val ∧ t.val < v)) =
      (fun t => p t && decide (s ≤ t.val)) := by
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  unfold dates
  rw [he,he']
  exact split p _ (List.sortedLT_finRange m).pairwise

abbrev Step (ι : Type) (m : ℕ) := Tile ι (Parcel ι) m

def Emits (D : Job X m) (g : ℤ) (L : Scene ι) (e : Step ι m) :=
  (running e.src → L.Ordinary D.T D.R (level D.a (g+1)) (startTime e.src)) ∧
  ∀ t ∈ e.dates, (e.info t).Good D.T L D.a g t.val ∧
    ∀ u, t.val ≤ u → startTime e.dst ≤ u+1 →
    (running e.dst → startTime e.dst ≤ u →
      L.Ordinary D.T D.R (level D.a (g+1)) (startTime e.dst)) →
      L.Next D.T D.R u D.a g t.val e.higher

structure StepOK (D : Job X m) (x y : ℚ) (g : ℤ) (e : Step ι m) : Prop where
  positive : startTime e.src < startTime e.dst
  time : e.dates = dates m (startTime e.src) (startTime e.dst)
  fee : e.credit = e.saved.credit
  valid : GoodRow D x y (g+1) e.src e.dst e.saved
  reports : x = cutoff D.a g → ∀ L w, FitsRow D x (startTime e.src) (startTime e.dst) e.saved L w → Emits D g L e

end Scene
end SAP.Quantitative.Saturation
