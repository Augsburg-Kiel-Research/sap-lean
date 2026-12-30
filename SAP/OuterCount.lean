/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterCompare

@[expose] public section

/-! Width of a vertical cut among extra tasks. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

def τ : ℚ := 1/2^3207
def ratio := (4/τ^2)/τ
def limit := ⌈ratio⌉₊ + 2
theorem tpos : 0 < τ := by unfold τ; positivity
theorem rpos : 0 < ratio := by have := tpos; unfold ratio; positivity

variable {iso : Finset (Bands.Segment (Place P.X))} {v : Span}

include D

theorem Rules.stack (hf : far = true)
    (safe : (system (s true) far).avoids iso false x v)
    (u : Finset (Place P.X)) (hu : u ⊆ s true)
    (pi : ∀ i ∈ u, (system (s true) far).pay i ⊆ iso)
    (live : ∀ i ∈ u, (Time.body P.X i.val.1).Has x)
    (ctr : ∀ i ∈ u, v.Has (center i)) :
    u.card ≤ ⌈ratio⌉₊ := by
  rcases u.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi,lo⟩ := exists_min_image u height h
  have hh := positive i
  have bounded (j) (hj : j ∈ u) : bot j + height j ≤ ratio * height i := by
    have hc : height j < (4/τ^2)*height i :=
      D.comparable hf safe (hu hi) (hu hj) (pi i hi) (pi j hj)
        (live _ hi) (live _ hj) (ctr i hi) (ctr j hj)
    have ht := (D.high hf (hu hj)).2.2.1
    have h' := (cap_bound (positive j)).2
    have h₂ : top j ≤ (2:ℚ)^3207*height j := by
      apply ht.trans
      exact ((div_le_self (cap_pos _).le (by norm_num : (1:ℚ) ≤ 4)).trans h').trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (positive j).le)
    rw [ratio,div_eq_inv_mul,show τ⁻¹ = (2:ℚ)^3207 by rw [τ,one_div,inv_inv],mul_assoc]
    exact h₂.trans (mul_le_mul_of_nonneg_left hc.le (by positivity))
  have sp (p) (hp : p ∈ u) (q) (hq : q ∈ u) (ne : p ≠ q) :
      top p ≤ bot q ∨ top q ≤ bot p :=
    (D.ok (hu hp) (hu hq) (by simpa using ne)).2
      ((Time.meet _ _ _).mp ⟨x,live _ hp,live _ hq⟩)
  have hc := count_stack u height bot _ _ hh (mul_pos rpos hh).le lo (fun p _ => floor p)
    bounded sp
  exact_mod_cast (le_of_mul_le_mul_right hc hh).trans (Nat.le_ceil _)

theorem Rules.vertical (hf : far = true)
    (safe : (system (s true) far).avoids iso false x v)
    (u : Finset (Place P.X)) (hu : u ⊆ s true)
    (pi : ∀ i ∈ u, (system (s true) far).pay i ⊆ iso)
    (touch : ∀ p, ∀ hp : p ∈ u, ∃ t, v.Has t ∧ At (D.mem (hu hp)) x t) :
    u.card ≤ limit := by
  let c := u.filter fun p => v.Has (center p)
  have cs : c ⊆ u := filter_subset _ _
  have he := vertical_ends (fun p hp q hq h => D.ok (hu hp) (hu hq) (by simpa using h))
    (fun p hp => D.mem (hu hp)) touch
  have hh := D.stack hf safe c (cs.trans hu) (fun i hi => pi i (cs hi))
    (fun i hi => (touch i (cs hi)).choose_spec.2.1) (fun i hi => (mem_filter.mp hi).2)
  rw [← card_filter_add_card_filter_not (s := u) (p := fun p => v.Has (center p))]
  exact Nat.add_le_add hh he

end SAP.Outer
