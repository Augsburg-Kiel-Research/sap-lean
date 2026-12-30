/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyZero

@[expose] public section

/-! A single shift of the palette recursion, including full-height tasks. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n)
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    [DecidableEq ι] [Fintype ι] (r : ℚ) (hr : 2*r < X.capacity)
    (a : ℕ) (base : Table ι)

def run := finish T (positiveTable T r hr a base)

theorem run_valid (hb : ∀ g, Sound T r a g base) :
    X.Valid (run T r hr a base) :=
  (final_spec T _ (roll_sound T r hr a base hb _ _)).1

variable {P : Classes ι} {T : Schedule P.X m} {a : ℕ} {w : ι → ℚ}
    {z : ι → Choice} {y : ι → ℝ} {base : Table ι}

omit [Fintype ι] in
theorem avoids_zero (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    {j : ι} (hj : j ∈ zeroMarks P) (i : ι) (hi : contribution P a w i ≠ 0) : ¬P.X.Meet i j := by
  obtain ⟨ht,he⟩ := mem_filter.mp hj
  intro hm
  have hw' : w i = 0 := by_contra fun hn => hw _ hn _ ht hm
  have hm' : i ∉ posMarks P := by
    intro h
    obtain ⟨hi',hg⟩ := mem_filter.mp h
    exact Classes.tall_separated hy hr hi' ht (by rintro rfl; contradiction) hm
  have ht' : i ∉ kept P a := by
    intro h
    exact he ((active (a := a) (g := group a (level (P.room i))) hy
      (hi := mem_filter.mpr ⟨h,rfl⟩)).2 j (mem_filter.mpr ⟨ht,hm⟩)).1
  exact hi (by simp [contribution,cash,hw',hm',ht'])

theorem all_cash (s : Finset ι) :
    credit T (cash P.X s) 0 m = P.X.value s := by
  rw [credit_cash,filter_true_of_mem]
  exact fun i _ => ⟨Nat.zero_le _,T.ends i⟩

theorem run_score (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ ≤ 1/2^2000)
    (hz : Divided P z y) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hb : ∀ h, Sound T P.r a h base)
    (hc : ∀ l u, l ≤ u → u ≤ m → credit T w l u ≤ P.X.value (base l u).tasks) :
    P.X.value P.H + credit T w 0 m + factor * P.X.value (kept P a) ≤
      P.X.value (run T P.r hr a base).tasks := by
  let H := positiveTable T P.r hr a base
  let js := enumerate T z (zeroMarks P)
  have hc' := positive_credit hy hr ht hz ha hw hb hc
  have hm (j : Mark ι) (hj : j ∈ js) := (listed T z (zeroMarks P) j).mp hj
  have ho : (zero T H).ordered js := by
    constructor
    · intro j hj
      obtain ⟨hj',hn⟩ := mem_filter.mp (hm j hj).1
      apply decide_eq_true
      exact le_antisymm (le_of_not_gt hn) (sub_nonneg.mpr (hy.height _ (Classes.mem_tall hj').1))
    · exact ordered T z (zeroMarks P) fun _ hi _ hj =>
        Classes.tall_separated hy hr (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have hi := prize_credit T P.r a (span T a) 0 m H (contribution P a w) (clean P T) hc'
    le_rfl none js (fun _ _ => .inr (Nat.zero_le _)) (fun _ _ => .inl (T.ends _))
    (fun j hj => boundary hy hr T (mem_filter.mp (hm j hj).1).1) ho.2 (Nat.zero_le _)
    (fun _ _ => ⟨Nat.zero_le _,T.ends _⟩) (fun j hj => avoids_zero hy hr hw (hm j hj).1)
  have hsum : P.X.value (posMarks P) + P.X.value (zeroMarks P) = P.X.value P.H :=
    sum_filter_add_sum_filter_not _ _ _
  have hs : Sound T P.r a (-(span T a:ℤ)) H := roll_sound T P.r hr a base hb _ _
  apply le_trans _ ((final_spec T H hs).2 js ho)
  rw [as_prize T H P.r a (span T a)]
  apply le_trans _ hi
  change _ ≤ credit T (fun i => (w i + cash P.X (posMarks P) i) + factor*cash P.X (kept P a) i)
      0 m + ((enumerate T z (zeroMarks P)).map fun j => P.X.profit j.1).sum
  rw [credit_add,credit_add,credit_mul,all_cash,all_cash,profit]
  linarith

end SAP.Tiny.Layer
