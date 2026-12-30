/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactTrim

@[expose] public section

/-! A centered coloring gives a chain bound independent of the number
of vertices. The relation used for connectivity may contain extra edges. -/
namespace SAP.Contact
open Finset
variable {α : Type} (R : α → α → Prop) (s : Finset α)

def Linked : Prop := ∀ p : α → Prop, (∀ a ∈ s, ∀ b ∈ s, R a b → (p a ↔ p b)) →
  ∀ a ∈ s, ∀ b ∈ s, p a ↔ p b

structure Centered (m : ℕ) (c : α → ℕ) : Prop where
  range : ∀ i ∈ s, c i < m
  center : ∀ t ⊆ s, t.Nonempty → Linked R t →
    ∃ i ∈ t, ∀ j ∈ t, j ≠ i → c j < c i

variable {R s} {m : ℕ} {c : α → ℕ}

theorem Linked.weaken {S : α → α → Prop} (h : Linked R s)
    (sub : ∀ a ∈ s, ∀ b ∈ s, R a b → S a b) : Linked S s :=
  fun p hp => h p (fun a ha b hb k => hp a ha b hb (sub a ha b hb k))

theorem Centered.restrict (h : Centered R s m c) {t : Finset α} (sub : t ⊆ s)
    (lt : ∀ i ∈ t, c i < m-1) : Centered R t (m-1) c :=
  ⟨lt,fun u hu => h.center u (hu.trans sub)⟩

variable [DecidableEq α]

theorem linked_path {l : List α} (h : l.IsChain R) : Linked R l.toFinset := by
  intro p hp a ha b hb
  have const : ∀ x ∈ l, ∀ y ∈ l, p x ↔ p y := by
    clear ha hb a b
    simp only [List.mem_toFinset] at hp
    induction l with
    | nil => simp
    | cons i l ih =>
      have ht := ih h.tail (fun x hx y hy => hp x (by simp [hx]) y (by simp [hy]))
      have hi (x) (hx : x ∈ i :: l) : p i ↔ p x := by
        rcases List.mem_cons.mp hx with rfl|hx
        · rfl
        cases l with
        | nil => contradiction
        | cons j l =>
          exact (hp i List.mem_cons_self j (by simp) (List.isChain_cons_cons.mp h).1).trans
            (ht j List.mem_cons_self x hx)
      exact fun _ hx _ hy => (hi _ hx).symm.trans (hi _ hy)
  exact const _ (List.mem_toFinset.mp ha) _ (List.mem_toFinset.mp hb)

theorem Centered.path (h : Centered R s m c) {l : List α}
    (mem : ∀ i ∈ l, i ∈ s) (nodup : l.Nodup) (chain : l.IsChain R) :
    l.length < 2^m := by
  induction m generalizing l s with
  | zero =>
    cases l with
    | nil => simp
    | cons a l => exact (Nat.not_lt_zero _ (h.range a (mem a List.mem_cons_self))).elim
  | succ m ih =>
    by_cases ne : l.toFinset.Nonempty
    · have sub : l.toFinset ⊆ s := fun i hi => mem i (List.mem_toFinset.mp hi)
      obtain ⟨i,hi,lt⟩ := h.center _ sub ne (linked_path chain)
      have bound := h.range _ (sub hi)
      obtain ⟨a,b,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hi)
      obtain ⟨na,nb,hne⟩ := List.nodup_append.mp nodup
      have ha : a.toFinset ⊆ (a ++ i :: b).toFinset :=
        fun _ h => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h))
      have hb : b.toFinset ⊆ (a ++ i :: b).toFinset :=
        fun _ h => List.mem_toFinset.mpr
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))
      have la : Centered R a.toFinset m c := h.restrict (ha.trans sub) (by
        intro j hj
        have := lt j (ha hj) (hne _ (List.mem_toFinset.mp hj) i List.mem_cons_self)
        omega)
      have lb : Centered R b.toFinset m c := h.restrict (hb.trans sub) (by
        intro j hj
        have ne : j ≠ i := by rintro rfl; exact (List.nodup_cons.mp nb).1 (List.mem_toFinset.mp hj)
        have := lt j (hb hj) ne
        omega)
      have ea := ih la (fun _ hj => List.mem_toFinset.mpr hj) na chain.left_of_append
      have eb := ih lb (fun _ hj => List.mem_toFinset.mpr hj)
        (List.nodup_cons.mp nb).2 chain.right_of_append.tail
      rw [List.length_append,List.length_cons,pow_succ]
      omega
    · cases l with
      | nil => simp
      | cons a l => exact (ne ⟨a,List.mem_toFinset.mpr List.mem_cons_self⟩).elim

theorem Centered.short {X : Instance α} {y : α → ℝ} {τ : ℚ}
    (h : Centered R s m c) (edges : ∀ i j, edge X s y τ i j → R j i) :
    Short (edge X s y τ) (2^m) := by
  intro i n p
  by_cases hi : i ∈ s
  · obtain ⟨l,hl,mem,ord,ch,eq⟩ := simple p hi
    have nd : l.Nodup := ord.imp (fun lt eq => (ne_of_gt lt) (congrArg y eq))
    rw [eq] at ch
    have lt := h.path (l := l) (fun i hi => (mem i hi).1) nd
      (ch.imp (fun ⦃_ _⦄ h => edges _ _ h))
    omega
  · cases p with
    | start => exact Nat.zero_le _
    | next _ e => exact (hi e.2.1).elim

end SAP.Contact
