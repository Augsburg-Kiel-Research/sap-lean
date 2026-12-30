/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionPositive

@[expose] public section

/-! A single shift of the palette recursion, including full-height tasks. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny (group)
open Tiny.Layer (Table room contained credit clean boundary cash posMarks zeroMarks finish final_spec
  zero all_cash credit_add credit_mul as_prize)
open Quantitative.Cutoff (e η n σ)
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    [DecidableEq ι] [Fintype ι] (r : ℚ) (hr : 2*r < X.capacity)
    (a : ℕ) (A : Plan) (base : Table ι)

omit [DecidableEq ι] [Fintype ι] in
theorem old_sound {r : ℚ} {a : ℕ} {A : Plan} {g : ℤ} {H : Table ι}
    (h : Sound T r a A g H) : Tiny.Layer.Sound T 0 0 0 H := by
  intro l u hl hu
  have hh := h _ _ hl hu
  refine ⟨hh.valid,hh.range,?_⟩
  intro i hi z hz p hp
  have hp' := (Tiny.member.mp hp).2
  unfold Tiny.Grid.right at hp'
  linarith [Tiny.left_nonneg p.2,Tiny.trial.width_pos p.2.1]

def run := finish T (positiveTable T r hr a A base)

theorem run_valid (hb : ∀ g, Sound T r a A g base) :
    X.Valid (run T r hr a A base) :=
  (final_spec T _ (old_sound T (roll_sound T r hr a A base hb _ _))).1

variable {P : Classes ι} {T : Schedule P.X m} {a : ℕ} {A : Plan} {V : Finset ι} {D : ι → Bool} {w : ι → ℚ}
    {z : ι → Choice} {y : ι → ℝ} {base : Table ι}

omit [Fintype ι] in
theorem avoids_zero (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity)
    (hV : V ⊆ P.near) (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    {j : ι} (hj : j ∈ zeroMarks P) (i : ι) (hi : contribution P V a w i ≠ 0) : ¬P.X.Meet i j := by
  obtain ⟨ht,he⟩ := mem_filter.mp hj
  intro hm
  have hw' : w i = 0 := by_contra fun hn => hw _ hn _ ht hm
  have hm' : i ∉ posMarks P := by
    intro h
    obtain ⟨hi',hg⟩ := mem_filter.mp h
    exact Classes.tall_separated hy hr hi' ht (by rintro rfl; contradiction) hm
  have ht' : i ∉ kept P V a := by
    intro h
    exact he ((active (a := a) (g := group a (bucket (P.room i))) hy hV
      (hi := mem_filter.mpr ⟨h,rfl⟩)).2 j (mem_filter.mpr ⟨ht,hm⟩)).1
  exact hi (by simp [contribution,cash,hw',hm',ht'])

theorem run_score (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ)
    (hz : Divided P z y) (hs : Sides P y D) (hv : Eligible P V A y D) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hb : ∀ h, Sound T P.r a A h base)
    (hc : ∀ l u, l ≤ u → u ≤ m → credit T w l u ≤ P.X.value (base l u).tasks) :
    P.X.value P.H + credit T w 0 m + factor * P.X.value (kept P V a) ≤
      P.X.value (run T P.r hr a A base).tasks := by
  let H := positiveTable T P.r hr a A base
  obtain ⟨z',_⟩ := Tiny.divide (P := P) hy
  let js := Tiny.Layer.enumerate T z' (zeroMarks P)
  have hc' := positive_credit hy hr ht hz hs hv ha hw hb hc
  have hm (j : Tiny.Layer.Mark ι) (hj : j ∈ js) := (Tiny.Layer.listed T z' (zeroMarks P) j).mp hj
  have ho : (zero T H).ordered js := by
    constructor
    · intro j hj
      obtain ⟨hj',hn⟩ := mem_filter.mp (hm j hj).1
      apply decide_eq_true
      exact le_antisymm (le_of_not_gt hn) (sub_nonneg.mpr (hy.height _ (Classes.mem_tall hj').1))
    · exact Tiny.Layer.ordered T z' (zeroMarks P) fun _ hi _ hj =>
        Classes.tall_separated hy hr (mem_filter.mp hi).1 (mem_filter.mp hj).1
  have hi := Tiny.Layer.prize_credit T P.r a (span T a) 0 m H (contribution P V a w) (clean P T) hc'
    le_rfl none js (fun _ _ => .inr (Nat.zero_le _)) (fun _ _ => .inl (T.ends _))
    (fun j hj => boundary hy hr T (mem_filter.mp (hm j hj).1).1) ho.2 (Nat.zero_le _)
    (fun _ _ => ⟨Nat.zero_le _,T.ends _⟩) (fun j hj => avoids_zero hy hr hv.sub hw (hm j hj).1)
  have hsum : P.X.value (posMarks P) + P.X.value (zeroMarks P) = P.X.value P.H :=
    sum_filter_add_sum_filter_not _ _ _
  have hs' : Sound T P.r a A (-(span T a:ℤ)) H := roll_sound T P.r hr a A base hb _ _
  apply le_trans _ ((final_spec T H (old_sound T hs')).2 js ho)
  rw [as_prize T H P.r a (span T a)]
  apply le_trans _ hi
  change _ ≤ credit T (fun i => (w i + cash P.X (posMarks P) i) + factor*cash P.X (kept P V a) i)
      0 m + ((Tiny.Layer.enumerate T z' (zeroMarks P)).map fun j => P.X.profit j.1).sum
  rw [credit_add,credit_add,credit_mul,all_cash,all_cash,Tiny.Layer.profit]
  linarith

end SAP.Position.Layer
