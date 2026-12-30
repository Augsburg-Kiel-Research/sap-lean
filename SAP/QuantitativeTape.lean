/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTrimReward

@[expose] public section

/-!
# A one-sided time path

The first unused edge is committed as part of the state. At a cut
of height `z`, consume the longest prefix with limits at most `z`.
An interval of heights then consumes exactly the intervening edges.
-/
namespace SAP.Quantitative.Trim
variable {E : Type}

structure Tape (E : Type) where
  edges : List E
  next : E → Option E → Bool
  start : Option E
  limit : E → ℚ
  prize : E → ℚ
  bound : ℕ

namespace Tape
variable (D : Tape E)

inductive Walk : Option E → Option E → List E → Prop
  | endAt (a : Option E) : Walk a a []
  | take {e : E} {a b : Option E} {xs : List E} :
      e ∈ D.edges → D.next e a → Walk a b xs → Walk (some e) b (e::xs)

def state (b : Option E) (es : List E) := es.head?.or b

def pay (es : List E) := (es.map D.prize).sum

def allows (z : ℚ) (es : List E) := ∀ e ∈ es, D.limit e ≤ z

def boundary (z : ℚ) (a : Option E) := ∀ e ∈ a, z < D.limit e

def blocked (z : ℚ) (es : List E) := (es.dropWhile (fun e => decide (D.limit e ≤ z))).head?

def ends := none :: D.edges.map some

variable {D} {e : E} {a b c : Option E} {xs ys : List E} {z z' : ℚ}

theorem Walk.state_eq (h : D.Walk a b xs) : state b xs = a := by
  cases h <;> rfl

theorem Walk.append (h : D.Walk a b xs) (g : D.Walk b c ys) :
    D.Walk a c (xs ++ ys) := by
  induction h with
  | endAt => exact g
  | take he hn _ ih => exact .take he hn (ih g)

theorem Walk.mem (h : D.Walk a b xs) : ∀ e ∈ xs, e ∈ D.edges := by
  induction h with
  | endAt => simp
  | take he hn _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact he
    · exact ih _ hi

theorem Walk.first (h : D.Walk a b xs) (hb : b ∈ D.ends) : a ∈ D.ends := by
  cases h with
  | endAt => exact hb
  | take he => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,he,rfl⟩)

theorem Walk.cut (h : D.Walk a b xs) (hz : D.boundary z b) :
    ∃ c pre post, xs = pre ++ post ∧ D.Walk a c pre ∧ D.Walk c b post ∧
      D.allows z pre ∧ D.boundary z c := by
  induction h with
  | endAt b => exact ⟨b,[],[],rfl,.endAt b,.endAt b,by simp [allows],hz⟩
  | @take e a b xs he hn hh ih =>
    rcases le_or_gt (D.limit e) z with hl | hl
    · obtain ⟨c,pre,post,rfl,h₁,h₂,h₃,h₄⟩ := ih hz
      refine ⟨c,e::pre,post,rfl,.take he hn h₁,h₂,?_,h₄⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hl
      · exact h₃ _ hi
    · exact ⟨some e,[],e::xs,rfl,.endAt _,.take he hn hh,by simp [allows],by simpa [boundary]⟩

theorem Walk.blocked (h : D.Walk a none ys) (hz : D.boundary z a) (hg : D.allows z xs) :
    D.blocked z (xs ++ ys) = a := by
  induction xs with
  | nil =>
    cases h with
    | endAt => rfl
    | @take e _ _ _ =>
      have he : ¬ D.limit e ≤ z := (hz e rfl).not_ge
      simp [Tape.blocked,he]
  | cons e xs ih =>
    have he := hg _ List.mem_cons_self
    simpa [Tape.blocked,he] using ih (fun i hi => hg _ (List.mem_cons_of_mem _ hi))

theorem allows_append : D.allows z (xs ++ ys) ↔ D.allows z xs ∧ D.allows z ys := by
  simp [allows,or_imp,forall_and]

theorem allows_mono (h : D.allows z xs) (he : z ≤ z') : D.allows z' xs :=
  fun i hi => (h i hi).trans he

theorem boundary_mono (h : D.boundary z a) (he : z' ≤ z) : D.boundary z' a :=
  fun i hi => he.trans_lt (h i hi)

theorem pay_append : D.pay (xs ++ ys) = D.pay xs + D.pay ys := by simp [pay]

end Tape
end SAP.Quantitative.Trim
