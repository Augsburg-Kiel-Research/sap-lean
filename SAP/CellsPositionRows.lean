/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionStep

@[expose] public section

/-! Bottom-up tabulation over all intervals. The recursion depth is
bounded by the binary sizes of the input residual heights, not by their
ratios. Each layer stores exactly (m+1)² interval entries. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny (group)
open Tiny.Layer (Table room contained credit clean boundary cache read)
open Quantitative.Cutoff (e η n σ)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

def span (a : ℕ) :=
  (T.ids.map fun i => (group a (bucket (room X i))).natAbs).sum

theorem span_bound (a : ℕ) (i : ι) :
    -(span T a : ℤ) ≤ group a (bucket (room X i)) ∧
      group a (bucket (room X i)) < (span T a : ℤ)+1 := by
  have h : (group a (bucket (room X i))).natAbs ≤ span T a := by
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨i,T.all i,rfl⟩)
  omega

variable [Fintype ι] [DecidableEq ι] (r : ℚ) (hr : 2*r < X.capacity)
    (a : ℕ) (A : Plan) (base : Table ι)

def roll : ℤ → ℕ → Table ι
  | _,0 => cache m base
  | g,d+1 =>
    let H := roll (g+1) d
    cache m (fun l u => entry T r a g A l u H hr.le)

def positiveTable := roll T r hr a A base (-(span T a:ℤ)) (2*span T a+1)

def Sound (g : ℤ) (H : Table ι) :=
  ∀ l u, l ≤ u → u ≤ m → Stored T r a g A l u (H l u)

theorem roll_sound (hb : ∀ g, Sound T r a A g base) (g : ℤ) (d : ℕ) :
    Sound T r a A g (roll T r hr a A base g d) := by
  induction d generalizing g with
  | zero =>
    intro l u hl hu
    rw [roll,read _ hl hu]
    exact hb _ _ _ hl hu
  | succ d ih =>
    intro l u hl hu
    rw [roll,read _ hl hu]
    exact (entry_spec T r a g A l u _ hr.le (ih _) hl hu).1

variable {P : Classes ι} {T : Schedule P.X m} {a : ℕ} {A : Plan} {V : Finset ι} {D : ι → Bool} {w : ι → ℚ}
    {z : ι → Choice} {y : ι → ℝ} {base : Table ι}

theorem roll_covers (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ)
    (hz : Divided P z y) (hs : Sides P y D) (hv : Eligible P V A y D) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hb : ∀ h, Sound T P.r a A h base)
    (hc : covers P V T a (span T a + 1) w base)
    (g : ℤ) (d : ℕ) (hd : g + d = (span T a:ℤ)+1) :
    covers P V T a g w (roll T P.r hr a A base g d) := by
  induction d generalizing g with
  | zero =>
    intro l u hl hu h₁ h₂
    rw [roll,read _ hl hu]
    simp only [Nat.cast_zero,add_zero] at hd
    exact hd.symm ▸ hc l u hl hu h₁ h₂
  | succ d ih =>
    intro l u hl hu h₁ h₂
    rw [roll,read _ hl hu]
    exact propagate T g hy hr ht hz hs hv ha hw _ (roll_sound T P.r hr a A base hb (g+1) d)
      (ih (g+1) (by omega)) l u hl hu h₁ h₂

end SAP.Position.Layer
