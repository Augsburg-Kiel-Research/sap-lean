/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepCells

@[expose] public section

/-!
# Shared cells and explicit reservations

The geometry uses the final, dilated coordinates. A shared destination is an
address interval with a nominal budget and a possibly larger actual width.
Overflow can be represented by one extra destination above the main strip.
An explicit reservation is a private interval. Eligibility can impose the
grid and size restrictions of the current trial.

The local packing lemma is separate from the sweep. Once each destination
has been packed inside its interval, translating its offsets gives one
fixed bottom for every label.
-/

namespace DSA.Sweep

structure Segment where
  lo : ℚ
  hi : ℚ

variable {ι : Type} {m : ℕ}

inductive Placement (m : ℕ) where
  | fixed : Segment → Placement m
  | shared : Fin m → Placement m

def Placement.dest : Placement m → Option (Fin m)
  | .fixed _ => none
  | .shared d => some d

structure Layout (ι : Type) (m : ℕ) where
  height : ℚ
  height_nonneg : 0 ≤ height
  cells : Fin m → Segment
  budget : Fin m → ℚ
  budget_nonneg : ∀ d, 0 ≤ budget d
  choice : ι → ℕ → Placement m
  eligible : ι → ℕ → Bool

namespace Layout

variable (G : Layout ι m) (X : Instance ι)

def span (i : ι) (c : ℕ) : Segment :=
  match G.choice i c with
  | .fixed s => s
  | .shared d => G.cells d

theorem span_shared {i : ι} {c : ℕ} {d : Fin m} (h : (G.choice i c).dest = some d) :
    G.span i c = G.cells d := by
  unfold span
  cases h' : G.choice i c with
  | fixed _ => simp [h', Placement.dest] at h
  | shared e =>
    obtain rfl : e = d := by simpa [h', Placement.dest] using h
    rfl

def Legal (i : ι) (c : ℕ) : Prop :=
  G.eligible i c = true ∧ 0 ≤ (G.span i c).lo ∧
  (G.span i c).lo + X.height i ≤ (G.span i c).hi ∧ (G.span i c).hi ≤ G.height

instance (i : ι) (c : ℕ) : Decidable (G.Legal X i c) := by
  unfold Legal
  infer_instance

/-- Equal explicit intervals still conflict. Only a shared destination
may serve two simultaneous requests at the same address. -/
def Compatible (i : ι) (c : ℕ) (j : ι) (b : ℕ) : Prop :=
  (G.span i c).hi ≤ (G.span j b).lo ∨ (G.span j b).hi ≤ (G.span i c).lo ∨
  ∃ d, (G.choice i c).dest = some d ∧ (G.choice j b).dest = some d

instance (i : ι) (c : ℕ) (j : ι) (b : ℕ) : Decidable (G.Compatible i c j b) := by
  unfold Compatible
  infer_instance

def rules : Rules ι m where
  allowed i c := decide (G.Legal X i c)
  compatible i c j b := decide (G.Compatible i c j b)
  usage i c d := if (G.choice i c).dest = some d then X.height i else 0
  budget := G.budget
  usage_nonneg := by
    intro i c d
    split
    · exact (X.pos i).le
    · exact le_rfl
  budget_nonneg := G.budget_nonneg

variable (cap : ℕ) (x : ι → ℕ)

/-- Jointly necessary and sufficient conditions for an accepting sweep. -/
structure Admissible [Fintype ι] : Prop where
  legal : ∀ i, x i ≤ cap ∧ G.Legal X i (x i)
  pairs : ∀ i j, i ≠ j → X.Meet i j → G.Compatible i (x i) j (x j)
  load : ∀ t d, ∑ i ∈ X.live t, (if (G.choice i (x i)).dest = some d then X.height i else 0)
    ≤ G.budget d

theorem feasible_iff_admissible [Fintype ι] [DecidableEq ι] {ids : List ι}
    (hn : ids.Nodup) (hall : ∀ i, i ∈ ids) :
    Feasible X (G.rules X) cap ids x ↔ G.Admissible X cap x := by
  rw [feasible_iff X (G.rules X) cap hn hall]
  simp only [rules, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.legal, h.pairs, h.load⟩⟩

theorem search_iff [Fintype ι] [DecidableEq ι] {ids : List ι}
    (hn : ids.Nodup) (hall : ∀ i, i ∈ ids) :
    (∃ y, assign X (G.rules X) cap ids = some y) ↔ ∃ z, G.Admissible X cap z := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (G.feasible_iff_admissible X cap y hn hall).mp
      (assign_sound X (G.rules X) cap hy)⟩
  · rintro ⟨z, hz⟩
    exact assign_complete X (G.rules X) cap hn
      ((G.feasible_iff_admissible X cap z hn hall).mpr hz)

/-- The subproblem in one shared destination. Labels assigned elsewhere
place no constraints on this subproblem. -/
structure Inside (d : Fin m) (z : ι → ℚ) : Prop where
  range : ∀ i, (G.choice i (x i)).dest = some d →
    0 ≤ z i ∧ z i + X.height i ≤ (G.cells d).hi - (G.cells d).lo
  sep : ∀ i j, i ≠ j → X.Meet i j →
    (G.choice i (x i)).dest = some d → (G.choice j (x j)).dest = some d →
    z i + X.height i ≤ z j ∨ z j + X.height j ≤ z i

/-- Add the destination bottom to the local offset. Explicit reservations
keep the prescribed bottom. -/
def bottom (z : Fin m → ι → ℚ) (i : ι) : ℚ :=
  (G.span i (x i)).lo + match (G.choice i (x i)).dest with
  | none => 0
  | some d => z d i

theorem bottom_shared {i : ι} {d : Fin m} (z : Fin m → ι → ℚ)
    (hi : (G.choice i (x i)).dest = some d) :
    G.bottom x z i = (G.cells d).lo + z d i := by
  simp [bottom, G.span_shared hi, hi]

variable {G X x cap} [Fintype ι] {z : Fin m → ι → ℚ}

theorem Admissible.inside_bounds (h : G.Admissible X cap x)
    (hz : ∀ d, G.Inside X x d (z d)) (i : ι) :
    (G.span i (x i)).lo ≤ G.bottom x z i ∧
    G.bottom x z i + X.height i ≤ (G.span i (x i)).hi := by
  cases hi : (G.choice i (x i)).dest with
  | none => simpa [bottom, hi] using (h.legal i).2.2.2.1
  | some d =>
    rw [G.bottom_shared x z hi, G.span_shared hi]
    obtain ⟨hl, hu⟩ := (hz d).range i hi
    constructor <;> linarith

theorem Admissible.separate (h : G.Admissible X cap x)
    (hz : ∀ d, G.Inside X x d (z d)) {i j : ι} (hij : i ≠ j) (hm : X.Meet i j) :
    G.bottom x z i + X.height i ≤ G.bottom x z j ∨
    G.bottom x z j + X.height j ≤ G.bottom x z i := by
  obtain ⟨hib, hit⟩ := h.inside_bounds hz i
  obtain ⟨hjb, hjt⟩ := h.inside_bounds hz j
  rcases h.pairs i j hij hm with hleft | hright | ⟨d, hi, hj⟩
  · exact Or.inl (hit.trans (hleft.trans hjb))
  · exact Or.inr (hjt.trans (hright.trans hib))
  · rw [G.bottom_shared x z hi, G.bottom_shared x z hj]
    rcases (hz d).sep i j hij hm hi hj with hle | hge
    · left; linarith
    · right; linarith

theorem Admissible.glue (h : G.Admissible X cap x)
    (hz : ∀ d, G.Inside X x d (z d)) :
    X.Fits (fun i => (G.bottom x z i : ℝ)) G.height := by
  refine ⟨by exact_mod_cast G.height_nonneg, ?_, ?_, ?_⟩
  · intro i
    exact_mod_cast (h.legal i).2.2.1.trans (h.inside_bounds hz i).1
  · intro i
    exact_mod_cast (h.inside_bounds hz i).2.trans (h.legal i).2.2.2.2
  · intro i j hij hm
    exact_mod_cast h.separate hz hij hm

theorem search_glue [DecidableEq ι] {ids : List ι}
    (hn : ids.Nodup) (hall : ∀ i, i ∈ ids)
    (hs : assign X (G.rules X) cap ids = some x)
    (hz : ∀ d, G.Inside X x d (z d)) :
    X.Fits (fun i => (G.bottom x z i : ℝ)) G.height :=
  ((G.feasible_iff_admissible X cap x hn hall).mp
    (assign_sound X (G.rules X) cap hs)).glue hz

end Layout
end DSA.Sweep
