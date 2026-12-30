/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Period

@[expose] public section

/-! A connected set of surviving vertices lies within a single period.
Give the lowest level priority, then use its recursive color. -/
namespace SAP.Contact
open Finset
variable {α : Type} {R : α → α → Prop} {s t : Finset α} {r d c : α → ℕ}
    {k m z w : ℕ}

theorem Levels.lift (l : Levels R s r d) (o : OrderWidth R s r k)
    (pos : 0 < m) (sub : t ⊆ s) (keep : ∀ i ∈ t, (d i + z) % m ≠ 0)
    (h : Centered (sameLevel R d) t w c) :
    Centered R t (w*m) (fun i => (m-1-(d i+z)%m)*w+c i) := by
  refine ⟨?_,?_⟩
  · intro i hi
    have le : m-1-(d i+z)%m+1 ≤ m := by omega
    have le' := Nat.mul_le_mul_right w le
    rw [Nat.add_mul,one_mul,mul_comm m] at le'
    have := h.range _ hi
    omega
  intro u hu ne con
  have us := hu.trans sub
  obtain ⟨a,ha,lo⟩ := u.exists_min_image d ne
  have same (j) (hj : j ∈ u) : (d j+z)/m = (d a+z)/m := by
    refine (con (fun i => (d i+z)/m = (d a+z)/m) ?_ j hj a ha).mpr rfl
    intro x hx y hy e
    have xy := l.step o (us hx) (us hy) e
    have yx := l.step o (us hy) (us hx) (o.symm _ (us hx) _ (us hy) e)
    rw [period_eq (keep x (hu hx)) (keep y (hu hy)) (by omega) (by omega)]
  have ln := level_link (d := d) (fun v hv i hi => (l.slope v (us hv) i
    (earlier_sub us hi)).1) (o.restrict us) con (d a) lo
  obtain ⟨i,hi,lt⟩ := h.center _ ((filter_subset (fun j => d j = d a) u).trans hu)
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩ ln
  obtain ⟨hi,eq⟩ := mem_filter.mp hi
  refine ⟨i,hi,?_⟩
  intro j hj ne
  rw [eq]
  rcases (lo j hj).eq_or_lt with e|e
  · rw [e]
    exact Nat.add_lt_add_left (lt _ (mem_filter.mpr ⟨hj,e.symm⟩) ne) _
  · have cmp := Nat.mod_add_div (d j+z) m
    rw [same _ hj] at cmp
    have ca := Nat.mod_add_div (d a+z) m
    have rem := Nat.mod_lt (d j+z) pos
    have le : m-1-(d j+z)%m+1 ≤ m-1-(d a+z)%m := by omega
    have le' := Nat.mul_le_mul_right w le
    rw [Nat.add_mul,one_mul] at le'
    have := h.range _ (hu hj)
    omega

end SAP.Contact
