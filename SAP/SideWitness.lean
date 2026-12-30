/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Isolation

@[expose] public section

/-! A lower task needs a height witness only for other lower tasks.
The bar of a higher copy always reaches the lower copy. -/
namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (l u : Finset ι)

def Controls (i : ι) (t : ℚ) (v : Finset ι) :=
  ∀ j ∈ v, P.X.Active j t → P.τ*P.X.height j ≤ P.X.height i

structure Witnesses : Prop where
  lower : l ⊆ P.small
  upper : u ⊆ P.small
  left : ∀ i ∈ l, ∃ k, P.X.Active i (P.X.start k) ∧ Controls P i (P.X.start k) l
  right : ∀ i ∈ u, ∃ k, P.X.Active i (P.X.start k) ∧ Controls P i (P.X.start k) (l ∪ u)

def seenAt (i : ι) (t : ℚ) :=
  (i ∈ l → Controls P i t l) ∧ (i ∈ u → Controls P i t (l ∪ u))

variable {P l u} {a : Answer ι} {S G : List ℚ} {i : ι}

theorem Witnesses.restrict (h : Witnesses P l u) {l' u' : Finset ι}
    (hl : l' ⊆ l) (hu : u' ⊆ u) : Witnesses P l' u' := by
  refine ⟨hl.trans h.lower,hu.trans h.upper,?_,?_⟩
  · intro j hj
    obtain ⟨k,hk,hc⟩ := h.left _ (hl hj)
    exact ⟨k,hk,fun i hi => hc _ (hl hi)⟩
  · intro j hj
    obtain ⟨k,hk,hc⟩ := h.right _ (hu hj)
    exact ⟨k,hk,fun i hi => hc _ (union_subset_union hl hu hi)⟩

theorem Witnesses.choose (h : Witnesses P l u) (i : ι) :
    ∃ k, P.X.Active i (P.X.start k) ∧ seenAt P l u i (P.X.start k) := by
  by_cases hu : i ∈ u
  · obtain ⟨k,hk,hc⟩ := h.right _ hu
    exact ⟨k,hk,fun _ j hj => hc j (mem_union_left _ hj),fun _ => hc⟩
  by_cases hl : i ∈ l
  · obtain ⟨k,hk,hc⟩ := h.left _ hl
    exact ⟨k,hk,fun _ => hc,fun e => (hu e).elim⟩
  exact ⟨i,⟨le_rfl,P.X.valid i⟩,fun e => (hl e).elim,fun e => (hu e).elim⟩

omit [DecidableEq ι] in
theorem lower_info {p : Place P.X} (hr : 2*P.r < P.X.capacity)
    (lo : a.addr p.val.1+P.X.height p.val.1 ≤ P.r)
    (eq : p.val.2.1 = a.addr p.val.1)
    (tight : P.τ*(a.addr p.val.1+P.X.height p.val.1) ≤ P.X.height p.val.1) :
    upper p = false ∧ P.τ*(inward p+height p/2) ≤ height p ∧ inward p ≤ P.r := by
  have b : bot p + height p ≤ P.r := by unfold bot; rwa [eq]
  have lt : center p < P.X.capacity-center p := by unfold center; linarith [positive p]
  refine ⟨decide_eq_false lt.not_ge,?_⟩
  rw [inward,min_eq_left lt.le,center,add_assoc,add_halves]
  exact ⟨by unfold bot; rwa [eq],by unfold bot; rw [eq]; unfold height; linarith [P.X.pos p.val.1]⟩

omit [DecidableEq ι] in
theorem upper_info {p : Place P.X} (hr : 2*P.r < P.X.capacity)
    (hi : flip P.X a.addr p.val.1+P.X.height p.val.1 ≤ P.r)
    (eq : p.val.2.1 = a.addr p.val.1)
    (tight : P.τ*(flip P.X a.addr p.val.1+P.X.height p.val.1) ≤ P.X.height p.val.1) :
    upper p = true ∧ P.τ*(inward p+height p/2) ≤ height p ∧ inward p ≤ P.r := by
  have he : flip P.X a.addr p.val.1 + P.X.height p.val.1 =
      P.X.capacity-center p+height p/2 := by unfold flip center bot; rw [eq]; ring
  rw [he] at hi tight
  have lt : P.X.capacity-center p ≤ center p := by linarith [positive p]
  rw [inward,min_eq_right lt]
  exact ⟨decide_eq_true lt,tight,by linarith [positive p]⟩

end SAP.Contact.Drawing
