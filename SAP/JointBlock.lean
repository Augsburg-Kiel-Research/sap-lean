/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointPaint

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Color
open Tiny (level pow2 bracket)
def block (r : ℕ) (h : ℚ) := (level h + r)/8
def safe (r : ℕ) (h : ℚ) := (level h + r) % 8 ≠ 0 ∧ (level h + r) % 8 ≠ 7

instance (r : ℕ) (h : ℚ) : Decidable (safe r h) := by unfold safe; infer_instance

theorem many (h : ℚ) : 6 ≤ ((Finset.range 8).filter fun r => safe r h).card := by
  let bad := ({((-level h)%8).toNat,((7-level h)%8).toNat} : Finset ℕ)
  have hc : bad.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hb : (Finset.range 8).filter (fun r => ¬safe r h) ⊆ bad := by
    intro i hi
    obtain ⟨hl,hh⟩ := mem_filter.mp hi
    have ht := mem_range.mp hl
    unfold safe at hh
    simp only [bad,mem_insert,mem_singleton]
    omega
  have he := (card_le_card hb).trans hc
  have ha := card_filter_add_card_filter_not (s := Finset.range 8) (fun r => safe r h)
  rw [card_range] at ha
  omega

variable {h g : ℚ} {r : ℕ}

theorem close (hh : 0 < h) (hg : 0 < g) (he : h ≤ 2*g) : level h ≤ level g+1 := by
  have hl := (bracket hh).1.trans he
  have hm := hl.trans_lt (mul_lt_mul_of_pos_left (bracket hg).2 (by norm_num : (0:ℚ) < 2))
  rw [← Tiny.succ,← Tiny.succ] at hm
  have := Tiny.mono.lt_iff_lt.mp hm
  omega

theorem aligned (hs : safe r h) (hh : 0 < h) (hg : 0 < g)
    (he : h ≤ 2*g) (he' : g ≤ 2*h) : block r g = block r h := by
  have := close hh hg he
  have := close hg hh he'
  unfold safe at hs
  unfold block
  omega

theorem different (r : ℕ) (hh : 0 < h) (hg : 0 < g) (he : 256*h ≤ g) :
    block r g ≠ block r h := by
  have h₁ := (mul_le_mul_of_nonneg_left (bracket hh).1 (by norm_num : (0:ℚ) ≤ 256)).trans he
  have h₂ := h₁.trans_lt (bracket hg).2
  rw [← Tiny.succ,show (256:ℚ) = 2^8 by norm_num] at h₂
  have hl : (2:ℚ)^8 * pow2 (level h) = pow2 (8+level h) := by
    rw [pow2,pow2,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
    rfl
  rw [hl] at h₂
  have := Tiny.mono.lt_iff_lt.mp h₂
  unfold block
  omega

end Color
end SAP.Joint
