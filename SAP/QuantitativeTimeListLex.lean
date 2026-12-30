/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeSorts

@[expose] public section

/-! Lexicographic ordering of variable-length lists of records. -/
namespace SAP.Runtime
open Finset

variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} [∀ x, LinearOrder (I x)] {e : Ω → R} {a : ∀ x, I x ↪ A}
    {s : ∀ x, Finset (I x)}
variable {l m : ∀ x, List (I x)} [DecidableEq A] [Inhabited A]

def listCode {α A : Type} (a : α ↪ A) : List α ↪ List A where
  toFun l := l.map a
  inj' := by
    intro l m h
    apply List.ext_getElem (by simpa using congrArg List.length h)
    intro i hi hj
    have := congrArg (fun u => u[i]?) h
    simp [hi,hj] at this
    exact this

private def ahead {α : Type} [LinearOrder α] (l m : List α) (i : ℕ) :=
  if h : i < l.length ∧ i < m.length then
    decide (l.take i = m.take i) && decide (l[i]'h.1 < m[i]'h.2)
  else false

private theorem list_lex {α : Type} [LinearOrder α] (l m : List α) :
    l ≤ m ↔ l = m.take l.length ∨
      (List.range (l.length - (l.length - m.length))).any (ahead l m) := by
  have key : l ≤ m ↔ @LE.le (List α) List.instLE l m := by rw [← not_lt];rfl
  rw [key]
  refine Iff.trans (List.le_iff_exists (l₁ := l) (l₂ := m)) ?_
  rw [List.any_eq_true]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,hi,hj,he,hl⟩
    refine ⟨i,List.mem_range.mpr (by omega),?_⟩
    rw [ahead,dite_eq_left ⟨hi,hj⟩,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    refine ⟨List.ext_getElem (by simp [Nat.min_eq_left hi.le,Nat.min_eq_left hj.le]) ?_,hl⟩
    intro j h h'
    have hji : j < i := by simpa [Nat.min_eq_left hi.le] using h
    simpa using he j hji
  · rintro ⟨i,hm,hl⟩
    have hh := List.mem_range.mp hm
    have hi : i < l.length ∧ i < m.length := by omega
    rw [ahead,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hl
    refine ⟨i,hi.1,hi.2,?_,hl.2⟩
    intro j hj
    have := congrArg (fun u => u[j]?) hl.1
    simpa [List.getElem?_take,hj,hj.trans hi.1,hj.trans hi.2] using this

theorem Sorts.lexList (h : Sorts e a) : Sorts e (fun x => listCode (a x)) := by
  constructor
  intro Γ B _ p z hz l m hl hm
  let L := fun x => List.range ((l x).length - ((l x).length - (m x).length))
  have h₁ : Scan z l (fun y => a (p y)) := hl
  have h₂ : Scan z m (fun y => a (p y)) := hm
  have hc : Runs z L := ((Scan.count h₁).subN ((Scan.count h₁).subN (Scan.count h₂))).range
  let c := read L z (fun _ x => x)
  have he (u : Cursor L) : u.item < (l u.w).length ∧ u.item < (m u.w).length := by
    have hu := List.mem_range.mp u.mem
    omega
  have hi : Runs c (fun u => u.item) := Runs.slot
  have ha := h₁.capture.get hi (fun u => by simp [(he u).1])
  have hb := h₂.capture.get hi (fun u => by simp [(he u).2])
  simp only [List.getElem_map] at ha hb
  have hd := h.le (fun u : Cursor L => p u.w) hz.capture hb ha
  have hp : Runs z (fun y => (L y).any (ahead (l y) (m y))) := by
    refine Scan.any hc.records _ ?_
    apply (((h₁.capture.take hi).equal (h₂.capture.take hi)).and hd.compl).congr
    intro u
    apply Bool.eq_iff_iff.mpr
    simp only [ahead,dite_eq_left (he u),Bool.and_eq_true,decide_eq_true_eq,not_le,
      ← List.map_take]
    exact and_congr_left' (listCode (a (p u.w))).injective.eq_iff
  apply ((h₁.equal (h₂.take (Scan.count h₁))).or hp).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,list_lex]
  exact or_congr (listCode (a (p x))).injective.eq_iff Iff.rfl

end SAP.Runtime
