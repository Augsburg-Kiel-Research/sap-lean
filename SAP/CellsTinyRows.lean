/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyStep

@[expose] public section

/-! Bottom-up tabulation over all intervals. The recursion depth is
bounded by the binary sizes of the input residual heights, not by their
ratios. Each layer stores exactly (m+1)² interval entries. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)

def matrix (m : ℕ) (H : Table ι) :=
  (List.range (m+1)).map fun l => (List.range (m+1)).map (H l)

def cache (m : ℕ) (H : Table ι) : Table ι :=
  let rows := matrix m H
  fun l u => ((rows[l]?).bind fun row => row[u]?).getD Instance.skip

theorem size (m : ℕ) (H : Table ι) :
    (matrix m H).length = m+1 ∧ ∀ row ∈ matrix m H, row.length = m+1 := by
  constructor
  · simp [matrix]
  · intro row h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp

theorem read (H : Table ι) {l u : ℕ} (hl : l ≤ u) (hu : u ≤ m) :
    cache m H l u = H l u := by
  have ht : l < m+1 := by omega
  have hv : u < m+1 := by omega
  simp [cache,matrix,List.getElem?_map,ht,hv]

def span (a : ℕ) :=
  (T.ids.map fun i => (group a (level (room X i))).natAbs).sum

theorem span_bound (a : ℕ) (i : ι) :
    -(span T a : ℤ) ≤ group a (level (room X i)) ∧
      group a (level (room X i)) < (span T a : ℤ)+1 := by
  have h : (group a (level (room X i))).natAbs ≤ span T a := by
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨i,T.all i,rfl⟩)
  omega

variable [Fintype ι] [DecidableEq ι] (r : ℚ) (hr : 2*r < X.capacity)
    (a : ℕ) (base : Table ι)

def roll : ℤ → ℕ → Table ι
  | _,0 => cache m base
  | g,d+1 =>
    let H := roll (g+1) d
    cache m (fun l u => entry T r a g l u H hr.le)

def positiveTable := roll T r hr a base (-(span T a:ℤ)) (2*span T a+1)

def Sound (g : ℤ) (H : Table ι) :=
  ∀ l u, l ≤ u → u ≤ m → Stored T r a g l u (H l u)

theorem roll_sound (hb : ∀ g, Sound T r a g base) (g : ℤ) (d : ℕ) :
    Sound T r a g (roll T r hr a base g d) := by
  induction d generalizing g with
  | zero =>
    intro l u hl hu
    rw [roll,read _ hl hu]
    exact hb _ _ _ hl hu
  | succ d ih =>
    intro l u hl hu
    rw [roll,read _ hl hu]
    exact (entry_spec T r a g l u _ hr.le (ih _) hl hu).1

variable {P : Classes ι} {T : Schedule P.X m} {a : ℕ} {w : ι → ℚ}
    {z : ι → Choice} {y : ι → ℝ} {base : Table ι}

theorem roll_covers (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ ≤ 1/2^2000)
    (hz : Divided P z y) (ha : a ∈ range n)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ P.H, ¬P.X.Meet i j)
    (hb : ∀ h, Sound T P.r a h base)
    (hc : covers P T a (span T a + 1) w base)
    (g : ℤ) (d : ℕ) (hd : g + d = (span T a:ℤ)+1) :
    covers P T a g w (roll T P.r hr a base g d) := by
  induction d generalizing g with
  | zero =>
    intro l u hl hu h₁ h₂
    rw [roll,read _ hl hu]
    simp only [Nat.cast_zero,add_zero] at hd
    exact hd.symm ▸ hc l u hl hu h₁ h₂
  | succ d ih =>
    intro l u hl hu h₁ h₂
    rw [roll,read _ hl hu]
    exact propagate T g hy hr ht hz ha hw _ (roll_sound T P.r hr a base hb (g+1) d)
      (ih (g+1) (by omega)) l u hl hu h₁ h₂

end SAP.Tiny.Layer
