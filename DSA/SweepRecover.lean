/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepGeometry
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the original requests

The search uses nominal heights. A successful assignment yields a family
of small-request instances, one per destination. Their peak bounds follow
from the actual sweep tests. After solving these instances, an expansion
map restores the original scale and inserts all box members.
-/

namespace DSA.Sweep

variable {ι κ : Type} {m : ℕ}

/-- An original request lives inside the lifetime of its object. Each
object has a packing of its own members. Individual requests correspond
to singleton fibers. Internal offsets use the original units. -/
structure Expansion (Y : Instance κ) (X : Instance ι) (scale : ℚ)
    (owner : κ → ι) (offset : κ → ℚ) : Prop where
  nonneg : 0 ≤ scale
  contain : ∀ i t, Y.Active i t → X.Active (owner i) t
  range : ∀ i, 0 ≤ offset i ∧ offset i + Y.height i ≤ scale * X.height (owner i)
  sep : ∀ i j, i ≠ j → Y.Meet i j → owner i = owner j →
    offset i + Y.height i ≤ offset j ∨ offset j + Y.height j ≤ offset i

def expand (scale : ℚ) (owner : κ → ι) (offset : κ → ℚ) (y : ι → ℚ) (i : κ) : ℚ :=
  scale * y (owner i) + offset i

namespace Expansion

variable {Y : Instance κ} {X : Instance ι} {scale : ℚ} {owner : κ → ι} {offset : κ → ℚ}

theorem restore (e : Expansion Y X scale owner offset) {y : ι → ℚ} {H : ℚ}
    (hy : X.Fits (fun i => (y i : ℝ)) H) :
    Y.Fits (fun i => (expand scale owner offset y i : ℝ)) (↑(scale * H) : ℝ) := by
  have hb (i : ι) : 0 ≤ y i := by exact_mod_cast hy.bottom i
  have ht (i : ι) : y i + X.height i ≤ H := by exact_mod_cast hy.top i
  have hH : 0 ≤ H := by exact_mod_cast hy.nonneg
  have hlow (i : κ) : scale * y (owner i) ≤ expand scale owner offset y i :=
    le_add_of_nonneg_right (e.range i).1
  have hhigh (i : κ) : expand scale owner offset y i + Y.height i ≤
      scale * (y (owner i) + X.height (owner i)) := by
    rw [expand, add_assoc, mul_add]
    exact add_le_add_right (e.range i).2 _
  have ordered (i j : κ) (h : y (owner i) + X.height (owner i) ≤ y (owner j)) :
      expand scale owner offset y i + Y.height i ≤ expand scale owner offset y j :=
    (hhigh i).trans ((mul_le_mul_of_nonneg_left h e.nonneg).trans (hlow j))
  refine ⟨by exact_mod_cast mul_nonneg e.nonneg hH, ?_, ?_, ?_⟩
  · intro i
    exact_mod_cast (mul_nonneg e.nonneg (hb (owner i))).trans (hlow i)
  · intro i
    exact_mod_cast (hhigh i).trans (mul_le_mul_of_nonneg_left (ht _) e.nonneg)
  · intro i j hij hm
    by_cases he : owner i = owner j
    · have hsep : expand scale owner offset y i + Y.height i ≤ expand scale owner offset y j ∨
          expand scale owner offset y j + Y.height j ≤ expand scale owner offset y i := by
        unfold expand
        rw [he]
        rcases e.sep i j hij hm he with h | h
        · left; linarith
        · right; linarith
      exact_mod_cast hsep
    · obtain ⟨t, hi, hj⟩ := Y.meet_iff.mp hm
      have hm' := X.meet_of_active (e.contain _ t hi) (e.contain _ t hj)
      have hd : y (owner i) + X.height (owner i) ≤ y (owner j) ∨
          y (owner j) + X.height (owner j) ≤ y (owner i) := by
        exact_mod_cast hy.sep (owner i) (owner j) he hm'
      exact_mod_cast hd.imp (ordered i j) (ordered j i)

end Expansion

/-- An interface to a small-request packing algorithm. Both load and
maximum height are bounded relative to the supplied capacity. -/
def SmallPack (X : Instance ι) [Fintype ι] [DecidableEq ι] (a ρ : ℚ) (pack : Finset ι → ℚ → ι → ℚ) : Prop :=
  ∀ (s : Finset ι) (C : ℚ), 0 ≤ C →
    (∀ t, ∑ i ∈ X.live t, (if i ∈ s then X.height i else 0) ≤ C) →
    (∀ i ∈ s, X.height i ≤ ρ * C) →
    (∀ i ∈ s, 0 ≤ pack s C i ∧ pack s C i + X.height i ≤ (1+a) * C) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j →
      pack s C i + X.height i ≤ pack s C j ∨ pack s C j + X.height j ≤ pack s C i)

namespace Layout

variable [Fintype ι] [DecidableEq ι] (G : Layout ι m)

def members (x : ι → ℕ) (d : Fin m) : Finset ι :=
  Finset.univ.filter fun i => (G.choice i (x i)).dest = some d

omit [DecidableEq ι] in
@[simp] theorem mem_members {x : ι → ℕ} {d : Fin m} {i : ι} :
    i ∈ G.members x d ↔ (G.choice i (x i)).dest = some d := by simp [members]

def offsets (x : ι → ℕ) (pack : Finset ι → ℚ → ι → ℚ) (d : Fin m) : ι → ℚ :=
  pack (G.members x d) (G.budget d)

variable {G} {X : Instance ι} {x : ι → ℕ} {cap : ℕ} {a ρ : ℚ}
  {pack : Finset ι → ℚ → ι → ℚ}

theorem Admissible.pack_cells (h : G.Admissible X cap x) (hp : SmallPack X a ρ pack)
    (small : ∀ i c d, c ≤ cap → G.Legal X i c → (G.choice i c).dest = some d →
      X.height i ≤ ρ * G.budget d)
    (space : ∀ d, (1+a) * G.budget d ≤ (G.cells d).hi - (G.cells d).lo) :
    ∀ d, G.Inside X x d (G.offsets x pack d) := by
  intro d
  have hload (t : ℚ) :
      ∑ i ∈ X.live t, (if i ∈ G.members x d then X.height i else 0) ≤ G.budget d := by
    simpa using h.load t d
  have hm (i : ι) (hi : i ∈ G.members x d) : X.height i ≤ ρ * G.budget d :=
    small i (x i) d (h.legal i).1 (h.legal i).2 (G.mem_members.mp hi)
  obtain ⟨hb, hs⟩ := hp _ _ (G.budget_nonneg d) hload hm
  constructor
  · intro i hi
    have hr := hb i (G.mem_members.mpr hi)
    exact ⟨hr.1, hr.2.trans (space d)⟩
  · intro i j hij hij' hi hj
    exact hs i (G.mem_members.mpr hi) j (G.mem_members.mpr hj) hij hij'

variable {Y : Instance κ} {scale : ℚ} {owner : κ → ι} {offset : κ → ℚ}

def recover (G : Layout ι m) (x : ι → ℕ) (pack : Finset ι → ℚ → ι → ℚ)
    (scale : ℚ) (owner : κ → ι) (offset : κ → ℚ) : κ → ℚ :=
  expand scale owner offset (G.bottom x (G.offsets x pack))

theorem recover_fits {ids : List ι} (hn : ids.Nodup) (hall : ∀ i, i ∈ ids)
    (hs : assign X (G.rules X) cap ids = some x)
    (hp : SmallPack X a ρ pack)
    (small : ∀ i c d, c ≤ cap → G.Legal X i c → (G.choice i c).dest = some d →
      X.height i ≤ ρ * G.budget d)
    (space : ∀ d, (1+a) * G.budget d ≤ (G.cells d).hi - (G.cells d).lo)
    (e : Expansion Y X scale owner offset) :
    Y.Fits (fun i => (G.recover x pack scale owner offset i : ℝ)) (↑(scale * G.height) : ℝ) := by
  have ha := (G.feasible_iff_admissible X cap x hn hall).mp
    (assign_sound X (G.rules X) cap hs)
  exact e.restore (ha.glue (ha.pack_cells hp small space))

end Layout

/-- Explicit reconstruction loss. The proof only needs a ≤ θ and
θ ≤ 1/1024, so it covers the smaller a used by the grids. -/
theorem reconstruction_loss {a θ : ℚ} (ha : 0 ≤ a) (hat : a ≤ θ) (ht : θ ≤ 1/1024) :
    (1+4*a)*(1+θ)^2*(1+2*a)*(1+a+128*θ) ≤ 1+150*θ := by
  have hn := ha.trans hat
  have h2 : (1+θ)^2 ≤ 1 + (5/2)*θ := by nlinarith
  have h3 : (1+4*a)*(1+θ)^2 ≤ 1+7*θ := by
    refine le_trans (mul_le_mul (show 1+4*a ≤ 1+4*θ by linarith) h2 (sq_nonneg _)
      (by linarith)) ?_
    nlinarith
  have h4 : (1+4*a)*(1+θ)^2*(1+2*a) ≤ 1+10*θ := by
    refine le_trans (mul_le_mul h3 (show 1+2*a ≤ 1+2*θ by linarith) (by linarith)
      (by linarith)) ?_
    nlinarith
  refine le_trans (mul_le_mul h4 (show 1+a+128*θ ≤ 1+129*θ by linarith) (by linarith)
    (by linarith)) ?_
  nlinarith

theorem reconstruction_bound {a θ τ H opt G : ℚ} (ha : 0 ≤ a) (hat : a ≤ θ)
    (ht : θ ≤ 1/1024) (htau : 0 ≤ τ) (hta : 2*τ ≤ a)
    (ho : 0 ≤ opt) (hH : 0 ≤ H) (hnear : H ≤ (1+θ)*opt)
    (hg : G ≤ (1+a)*(1+a+128*θ)) :
    ((1+4*a)*(1+θ)*H*(1+τ))*G ≤ (1+150*θ)*opt := by
  have hn := ha.trans hat
  have hscale : 0 ≤ (1+4*a)*(1+θ)*H*(1+τ) := by positivity
  have hl : (1+τ)*(1+a) ≤ 1+2*a := by nlinarith
  calc
    _ ≤ ((1+4*a)*(1+θ)*H*(1+τ))*((1+a)*(1+a+128*θ)) :=
      mul_le_mul_of_nonneg_left hg hscale
    _ = (1+4*a)*(1+θ)*H*((1+τ)*(1+a))*(1+a+128*θ) := by ring
    _ ≤ (1+4*a)*(1+θ)*((1+θ)*opt)*(1+2*a)*(1+a+128*θ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hnear (by positivity)) hl
          (by positivity) (by positivity)) (by positivity)
    _ = (1+4*a)*(1+θ)^2*(1+2*a)*(1+a+128*θ)*opt := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (reconstruction_loss ha hat ht) ho

end DSA.Sweep
