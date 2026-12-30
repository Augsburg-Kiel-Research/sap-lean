/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTapeTable

@[expose] public section

/-!
# Sections of a one-sided time path

Read the committed edge at any intermediate height. Joining sections
does not change any of these readings, including at the seam.
-/
namespace SAP.Quantitative.Trim.Tape
variable {E : Type} (D : Tape E) (l r : ℚ) (a b : Option E) (es : List E)

def see (z : ℚ) := state b (es.dropWhile (fun e => decide (D.limit e ≤ z)))

structure Section : Prop where
  le : l ≤ r
  walk : D.Walk a b es
  left : D.boundary l a
  right : D.boundary r b
  admits : D.allows r es
  last : b ∈ D.ends

variable {D l r a b es} {u z : ℚ} {c : Option E} {xs ys : List E}

namespace Section

theorem first (h : D.Section l r a b es) : a ∈ D.ends := h.walk.first h.last

theorem zero (h : D.Section l r a b es) : D.Section l l a a [] :=
  ⟨le_rfl,.endAt _,h.left,h.left,by simp [allows],h.first⟩

theorem append (h : D.Section l u a b xs) (g : D.Section u r b c ys) :
    D.Section l r a c (xs ++ ys) :=
  ⟨h.le.trans g.le,h.walk.append g.walk,h.left,g.right,
    allows_append.mpr ⟨allows_mono h.admits g.le,g.admits⟩,g.last⟩

theorem cut (h : D.Section l r a b es) (hl : l ≤ u) (hr : u ≤ r) :
    ∃ c xs ys, es = xs ++ ys ∧ D.Section l u a c xs ∧ D.Section u r c b ys := by
  obtain ⟨c,xs,ys,he,hx,hy,hu,hc⟩ := h.walk.cut (boundary_mono h.right hr)
  subst es
  exact ⟨c,xs,ys,rfl,⟨hl,hx,h.left,hc,hu,hy.first h.last⟩,
    ⟨hr,hy,hc,h.right,(allows_append.mp h.admits).2,h.last⟩⟩

theorem below (h : D.Section l r a b es) (hz : z ≤ l) : D.see b es z = a := by
  have hh := boundary_mono h.left hz
  cases h.walk with
  | endAt => rfl
  | @take e _ _ _ =>
    have he := (hh e rfl).not_ge
    simp [see,he,state]

theorem past (h : D.allows z xs) : D.see c (xs ++ ys) z = D.see c ys z := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have he := h _ List.mem_cons_self
    simpa [see,he] using ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))

theorem above (h : D.Section l r a b es) (hz : r ≤ z) : D.see b es z = b := by
  rw [← List.append_nil es,past (allows_mono h.admits hz)]; rfl

theorem early (h : D.Section u r b c ys) (hz : z ≤ u) :
    D.see c (xs ++ ys) z = D.see b xs z := by
  induction xs with
  | nil => exact h.below hz
  | cons e xs ih =>
    by_cases he : D.limit e ≤ z
    · simpa [see,he] using ih
    · simp [see,he,state]

end Section

variable [DecidableEq E]

instance (D : Tape E) (a : Option E) (l : ℚ) : Decidable (D.boundary l a) := by
  unfold boundary; infer_instance

def extensions (D : Tape E) (l r : ℚ) (a b : Option E) :=
  if l ≤ r ∧ D.boundary l a ∧ D.boundary r b ∧ b ∈ D.ends then
    choices b (D.table r b D.bound) a else []

theorem extensions_spec (h : es ∈ D.extensions l r a b) : D.Section l r a b es := by
  unfold extensions at h
  split at h
  next hh =>
    obtain ⟨hm,he⟩ := List.mem_filter.mp h
    obtain ⟨hw,hg⟩ := table_spec hm
    rw [of_decide_eq_true he] at hw
    exact ⟨hh.1,hw,hh.2.1,hh.2.2.1,hg,hh.2.2.2⟩
  next => simp at h

theorem extensions_bound (h : D.Section l r a b es) (hn : es.length ≤ D.bound) :
    ∃ xs ∈ D.extensions l r a b, D.pay es ≤ D.pay xs := by
  obtain ⟨xs,hm,he,hp⟩ := table_bound h.last h.walk h.admits hn
  rw [extensions,ite_eq_left ⟨h.le,h.left,h.right,h.last⟩]
  exact ⟨xs,List.mem_filter.mpr ⟨hm,decide_eq_true he⟩,hp⟩

end SAP.Quantitative.Trim.Tape
