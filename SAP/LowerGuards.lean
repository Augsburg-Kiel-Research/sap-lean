/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-!
# Anchors and guards for arbitrary real addresses

Only intersections of lifetimes and prescribed heights are needed. Neither
the positions of the anchors nor those of the dividers are input data.
-/

namespace SAP.Lower

variable {ι : Type} {X : SAP.Instance ι} {s : Finset ι} {y : ι → ℝ}

/-- Two distinct selected tasks whose lifetimes intersect. -/
structure Together (X : SAP.Instance ι) (s : Finset ι) (i j : ι) : Prop where
  left : i ∈ s
  right : j ∈ s
  ne : i ≠ j
  meet : X.Meet i j

theorem Together.sep {i j : ι} (h : Together X s i j) (hy : X.Fits s y) :
    y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i :=
  hy.sep i h.left j h.right h.ne h.meet

theorem reflect (hy : X.Fits s y) :
    X.Fits s (fun i => (X.capacity : ℝ)-y i-X.height i) := by
  constructor
  · intro i hi
    linarith [hy.top i hi]
  · intro i hi
    linarith [hy.bottom i hi]
  · intro i hi j hj hne hm
    rcases hy.sep i hi j hj hne hm with h|h
    · right; linarith
    · left; linarith

theorem complementary {i j : ι} (hy : X.Fits s y) (h : Together X s i j)
    (he : X.height i+X.height j = X.capacity) :
    y i = 0 ∨ y i+X.height i = X.capacity := by
  have he' : (X.height i : ℝ)+X.height j = X.capacity := by exact_mod_cast he
  rcases h.sep hy with hu|hu
  · left
    linarith [hy.bottom i h.left,hy.top j h.right]
  · right
    linarith [hy.bottom j h.right,hy.top i h.left]

/-- Orient the layout once. The lower anchor starts at zero and the upper
anchor ends at capacity. The chosen addresses are the original ones or a
single reflection of the entire layout. -/
theorem orient {upper lower uc lc : ι} (hy : X.Fits s y)
    (hu : Together X s upper uc) (hl : Together X s lower lc)
    (ha : Together X s upper lower) (heu : X.height upper + X.height uc = X.capacity)
    (hel : X.height lower + X.height lc = X.capacity) :
    ∃ z, X.Fits s z ∧ z lower = 0 ∧ z upper+X.height upper = X.capacity ∧
      (z = y ∨ z = fun i => (X.capacity : ℝ)-y i-X.height i) := by
  rcases complementary hy hu heu with h₁|h₁ <;>
    rcases complementary hy hl hel with h₂|h₂
  · rcases ha.sep hy with h|h
    · linarith [X.height_pos upper]
    · linarith [X.height_pos lower]
  · refine ⟨_, reflect hy, ?_, ?_, Or.inr rfl⟩ <;> linarith
  · exact ⟨y,hy,h₂,h₁,Or.inl rfl⟩
  · rcases ha.sep hy with h|h
    · linarith [X.height_pos lower]
    · linarith [X.height_pos upper]

structure Frame (X : SAP.Instance ι) (s : Finset ι) (y : ι → ℝ)
    (lower upper : ι) : Prop where
  fit : X.Fits s y
  bottom : y lower = 0
  top : y upper+X.height upper = X.capacity

namespace Frame

variable {lower upper : ι} (h : Frame X s y lower upper)

include h

theorem above {i : ι} (hlo : Together X s lower i) :
    (X.height lower : ℝ) ≤ y i := by
  rcases hlo.sep h.fit with h'|h'
  · linarith [h.bottom]
  · linarith [h.bottom,h.fit.bottom i hlo.right,X.height_pos i]

theorem below {i : ι} (hup : Together X s upper i) :
    y i+X.height i ≤ y upper := by
  rcases hup.sep h.fit with h'|h'
  · linarith [h.top,h.fit.top i hup.right,X.height_pos i]
  · exact h'

/-- The lower guard need not meet the lower anchor. -/
theorem starting_guard {i a : ι} (hlo : Together X s lower i)
    (hua : Together X s upper a) (hai : Together X s a i)
    (ha : X.capacity-X.height lower-X.height upper < X.height a) :
    (X.height a : ℝ) ≤ y i := by
  have ha' : (X.capacity : ℝ)-X.height lower-X.height upper < X.height a := by
    exact_mod_cast ha
  rcases hai.sep h.fit with h'|h'
  · linarith [h.fit.bottom a hua.right]
  · linarith [h.above hlo,h.below hua,h.top,X.height_pos i]

/-- The upper guard need not meet the upper anchor. -/
theorem ending_guard {i b : ι} (hup : Together X s upper i)
    (hlb : Together X s lower b) (hbi : Together X s b i)
    (hb : X.capacity-X.height lower-X.height upper < X.height b) :
    y i+X.height i ≤ (X.capacity : ℝ)-X.height b := by
  have hb' : (X.capacity : ℝ)-X.height lower-X.height upper < X.height b := by
    exact_mod_cast hb
  rcases hbi.sep h.fit with h'|h'
  · linarith [h.above hlb,h.below hup,h.top,X.height_pos i]
  · linarith [h.fit.top b hlb.right]

theorem fixed_divider {i a b : ι} (hlo : Together X s lower i) (hup : Together X s upper i)
    (hua : Together X s upper a) (hai : Together X s a i)
    (hlb : Together X s lower b) (hbi : Together X s b i)
    (ha : X.capacity-X.height lower-X.height upper < X.height a)
    (hb : X.capacity-X.height lower-X.height upper < X.height b)
    (he : X.height a+X.height i+X.height b = X.capacity) :
    y i = X.height a ∧ y i+X.height i = (X.capacity : ℝ)-X.height b := by
  have he' : (X.height a : ℝ)+X.height i+X.height b = X.capacity := by exact_mod_cast he
  have h₁ := h.starting_guard hlo hua hai ha
  have h₂ := h.ending_guard hup hlb hbi hb
  constructor <;> linarith

/-- An earlier initial task cannot slip into the gap below the divider,
even if it starts before the lower anchor. -/
theorem initial_above_divider {i a k : ι} (hlo : Together X s lower k)
    (hua : Together X s upper a) (hak : Together X s a k)
    (ha : X.capacity-X.height lower-X.height upper < X.height a)
    (hfix : y i = X.height a) (hik : Together X s i k) :
    y i+X.height i ≤ y k := by
  rcases hik.sep h.fit with h'|h'
  · exact h'
  · linarith [h.starting_guard hlo hua hak ha,X.height_pos k]

end Frame
end SAP.Lower
