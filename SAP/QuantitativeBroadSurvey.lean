/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadPlacement

@[expose] public section

/-!
# Extending the height graph beyond the slab

Clamp reads and path endpoints to the actual slab. Require
ineligibility beyond either end, and for every name exclude a
positive test at the upper end if there are higher slabs.
-/
namespace SAP.Quantitative.Trim.Broad
variable {ι σ W : Type} (D : Survey σ W) (test : Test ι σ)
    (roof l r : ℚ) (b : σ)

def project : Survey σ W where
  states := D.states
  options u v := D.options (clip l r u) (clip l r v)
  pay := D.pay
  join := D.join
  atHeight a c x z := D.atHeight a c x (clip l r z)
  Path u v := D.Path (clip l r u) (clip l r v)
  short := D.short
  valid := D.valid
  realize := D.realize
  first h := D.first h
  last h := D.last h
  glue h g := D.glue h g
  add := D.add
  left h g hz := D.left h g (clip_mono _ _ hz)
  right h g hz := D.right h g (clip_mono _ _ hz)
  split h hs hl hr := D.split h hs (clip_mono _ _ hl) (clip_mono _ _ hr)

def check : Test ι σ := fun i z a =>
  decide (l ≤ z ∧ z ≤ r ∧ test i z a ∧ (r < roof → ¬test i r b))

variable {D test roof l r b} {u v z : ℚ} {a : σ} {x : W} {i : ι}

theorem inside (hl : l ≤ z) (hr : z ≤ r) : clip l r z = z := by
  rw [clip,max_eq_right hl,min_eq_right hr]

theorem projected (hl : u ≤ l) (hr : r ≤ v) (hle : l ≤ r) :
    (project D l r).Path u v a b x ↔ D.Path l r a b x := by
  change D.Path (clip l r u) (clip l r v) a b x ↔ _
  rw [clip,clip,max_eq_left hl,max_eq_right (hle.trans hr),min_eq_right hle,min_eq_left hr]

theorem pass (z : ℚ) :
    (project D l r).passes (check test roof l r b) a b x i z ↔
      l ≤ z ∧ z ≤ r ∧ D.passes test a b x i z ∧ (r < roof → ¬test i r b) := by
  rw [Survey.passes,check,decide_eq_true_eq]
  exact and_congr_right fun hl => and_congr_right fun hr => by simp only [project,Survey.passes,inside hl hr]

theorem regular (h : Regular D test l r a b) (hl : u ≤ l) (hr : r ≤ v) (hle : l ≤ r) :
    Regular (project D l r) (check test roof l r b) u v a b := by
  intro x hx i p q z _ hp hq _ h₁ h₂
  rw [pass] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans hp,hq.trans h₂.2.1,h _ ((projected hl hr hle).mp hx) _ _ _ _
    h₁.1 hp hq h₂.2.1 h₁.2.2.1 h₂.2.2.1,h₁.2.2.2⟩

end SAP.Quantitative.Trim.Broad
