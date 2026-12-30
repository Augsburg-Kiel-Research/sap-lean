/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterRules

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

omit [DecidableEq ι] in
theorem system_mem {E : Finset (Place P.X)} (hp : p ∈ (system E far).small) :
    far = true ∧ p ∈ E := by
  cases far <;> simp_all [system]

include D
theorem Rules.high (hf : far = true) (hp : p ∈ s true) :
    0 < height p ∧ height p ≤ center p ∧
    top p ≤ ceiling (height p)/4 ∧ ceiling (height p)/2 < line p ∧
    line p ≤ ceiling (height p) ∧ line p ≤ 2^3206*height p := by
  obtain ⟨hl,hu,_⟩ := D.outer hf hp
  have hh := positive p
  have hc := cap_pos (height p)
  have he := (cap_bound hh).2
  unfold line center
  unfold top at *
  refine ⟨hh,?_,?_,?_,?_,le_trans ?_ he⟩ <;> linarith only [hh,hl,hu,hc]

theorem Rules.geometry : (system (s true) far).Geometry := by
  have ok (p) (hp : p ∈ (system (s true) far).small) : far = true ∧ p ∈ s true := by
    exact system_mem (P := P) hp
  refine ⟨by change (0:ℚ) < 1 / 2^3207; positivity, by
    change (1:ℚ) / 2^3207 ≤ 1
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num)),fun p _ => positive p,?_,?_⟩
  · intro p hp
    obtain ⟨hf,h⟩ := ok p hp
    obtain ⟨hh,_,ht,hl,_⟩ := D.high hf h
    change height p ≤ 2*line p
    unfold top at ht
    linarith only [floor p,ht,hl,hh]
  · intro p hp
    obtain ⟨hf,h⟩ := ok p hp
    obtain ⟨hh,_,_,_,_,le⟩ := D.high hf h
    change 1/2^3207*(line p + height p/2) ≤ height p
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    rw [show (3207:ℕ) = 3206+1 by rfl,pow_succ,mul_right_comm]
    have big : height p ≤ 2^3206*height p := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
    rw [mul_two]
    exact add_le_add le ((half_le_self hh.le).trans big)

theorem Rules.high_busy (h : (system (s true) far).busy p x) :
    far = true ∧ p ∈ s true ∧ (Time.body P.X p.val.1).Has x ∧
    ∃ j ∈ s true, (Time.body P.X j.val.1).Has x ∧ 2 * line p < height j := by
  obtain ⟨hl,j,hb,hj⟩ := h
  have hh : far = true ∧ p ∈ s true := system_mem (P := P) hb.1
  have hh' : far = true ∧ j ∈ s true := system_mem (P := P) hb.2.1
  exact ⟨hh.1,hh.2,hl,j,hh'.2,hj,D.geometry.order hb⟩

theorem Rules.high_clear (hf : far = true) (hp : p ∈ s true) (hq : q ∈ s true)
    (hy : (extended L q (D.mem hq)).Has (line p)) : False := by
  obtain ⟨_,_,_,hl,hu,_⟩ := D.high hf hp
  obtain ⟨_,_,ht,_,_,_⟩ := D.high hf hq
  have hq' := (D.outer hf hq).1
  have hh : height q ≤ line p := hq'.trans ((le_add_of_nonneg_right
    (radius_pos L).le).trans hy.1)
  have he : line p ≤ ceiling (height q)/2 := hy.2.trans (max_le le_rfl
    ((sub_le_self _ (radius_pos L).le).trans (ht.trans
      (by linarith only [cap_pos (height q)]))))
  rcases gap (positive p) (positive q) (D.color p hp q hq) with h|h|h
  · linarith only [h,hl,he]
  · linarith only [h,hu,hh,positive q]
  · have hs := (D.high hf hp).2.2.1
    unfold top at hs
    linarith only [h,hs,hl,he,floor p,positive p]

end SAP.Outer
