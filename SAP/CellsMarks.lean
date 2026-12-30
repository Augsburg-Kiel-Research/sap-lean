/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsNetworkOutput

@[expose] public section

/-!
# Disjoint marked intervals with stored gap rewards

A state remembers the most recently announced mark. The interval of a
new mark must start at or after the present task and the previous mark
must already have ended. Marks can thus be announced before their starts,
so an arrival can immediately test whether it reaches a marked interval.
Every later announcement is still checked against the stored endpoints.

A transition from mark p to mark j earns the gap between them and j's
profit. It also replaces the old final gap by the new final gap. Hence no
extra stage is needed for a trailing interval, even on an empty input.
-/

namespace SAP.Cells
structure Marks {ι : Type} {I : Instance ι} {m : ℕ} (T : Schedule I m)
    (J : Type) (k : ℕ) where
  marks : List J
  all : ∀ j, j ∈ marks
  usable : J → Bool
  label : J → ι
  openAt : J → Fin k → Bool
  permit : ι → Bool
  gain : J → ℚ
  gap : Option J → Option J → ℚ

namespace Marks

variable {ι J : Type} {I : Instance ι} {m k : ℕ} {T : Schedule I m}
    (P : Marks T J k)

structure Arc (ι J : Type) where
  task : ι
  prev : Option J
  add : Option J
deriving DecidableEq

def first (j : J) := T.first (P.label j)
def last (j : J) := T.last (P.label j)

theorem length (j : J) : P.first j ≤ P.last j := T.length _

def hits (i : ι) (j : J) := T.first i ≤ P.last j ∧ P.first j ≤ T.last i

instance hitsDec (i : ι) (j : J) : Decidable (P.hits i j) := by
  unfold hits
  infer_instance

theorem hits_iff (i : ι) (j : J) : P.hits i j ↔ I.Meet i (P.label j) := by
  constructor
  · intro h
    rcases le_total (T.first i) (P.first j) with hi|hj
    · have ha := (T.starts i (P.label j)).mp ⟨hi,h.2⟩
      exact ⟨ha.1.trans_lt (I.valid _),ha.2⟩
    · have ha := (T.starts (P.label j) i).mp ⟨hj,h.1⟩
      exact ⟨ha.2,ha.1.trans_lt (I.valid _)⟩
  · intro h
    rcases le_total (I.start i) (I.start (P.label j)) with hi|hj
    · obtain ⟨hl,hu⟩ := (T.starts i (P.label j)).mpr ⟨hi,h.2⟩
      exact ⟨hl.trans (T.length _),hu⟩
    · obtain ⟨hl,hu⟩ := (T.starts (P.label j) i).mpr ⟨hj,h.1⟩
      exact ⟨hu,hl.trans (T.length _)⟩

def vacant (s : Option J) (i : ι) := ∀ j ∈ s, P.last j < T.first i

instance vacantDec (s : Option J) (i : ι) : Decidable (P.vacant s i) := by
  unfold vacant
  infer_instance

def choices (i : ι) (s : Option J) :=
  (⟨i,s,none⟩ : Arc ι J) :: (P.marks.filter fun j =>
    decide (P.vacant s i ∧ P.usable j ∧ T.first i ≤ P.first j)).map fun j => ⟨i,s,some j⟩

def after (a : Arc ι J) := a.add.or a.prev

def pay (a : Arc ι J) :=
  match a.add with
  | none => 0
  | some j => P.gap a.prev (some j) + P.gain j + P.gap (some j) none - P.gap a.prev none

def limit (a : Arc ι J) (c : Fin k) :=
  match a.add with
  | none => m
  | some j => if P.openAt j c then m else P.first j

def allow (a : Arc ι J) (c : Fin k) :=
  match after a with
  | none => false
  | some j => decide (P.permit a.task ∧ P.hits a.task j ∧ P.openAt j c)

def network : Network ι (Option J) (Arc ι J) k where
  start := none
  vertices := none :: P.marks.map some
  covered s := by cases s <;> simp [P.all]
  edges := P.choices
  total _ _ := List.cons_ne_nil _ _
  dst := after
  limit := P.limit
  allowed := P.allow
  reward := P.pay

theorem choice {a : Arc ι J} {i : ι} {s : Option J} :
    a ∈ P.network.edges i s ↔ a.task = i ∧ a.prev = s ∧
      ∀ j ∈ a.add, P.vacant s i ∧ P.usable j ∧ T.first i ≤ P.first j := by
  obtain ⟨t,p,u⟩ := a
  cases u <;> simp [network,choices,Arc.mk.injEq,P.all]; grind

def selected (es : List (Arc ι J)) := es.filterMap Arc.add

def prize : Option J → List J → ℚ
  | s,[] => P.gap s none
  | s,j::js => P.gap s (some j) + P.gain j + prize (some j) js

def ordered (js : List J) :=
  (∀ j ∈ js, P.usable j = true) ∧ js.Pairwise fun j l => P.last j < P.first l

def offered (js : List J) (i : ι) (c : Fin k) :=
  P.permit i = true ∧ (∃ j ∈ js, P.hits i j) ∧ ∀ j ∈ js, P.hits i j → P.openAt j c = true

theorem rewards {xs : List ι} {s : Option J} {es : List (Arc ι J)}
    (hr : P.network.Route xs s es) :
    P.gap s none + P.network.rewardOf es = P.prize s (selected es) := by
  induction xs generalizing s es with
  | nil => cases es <;> first | contradiction | simp [Network.rewardOf,prize,selected]
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      have h := ih hr.2
      have ha := (P.choice.mp hr.1).2.1
      have he : P.network.rewardOf (a::es) = P.pay a + P.network.rewardOf es := rfl
      rw [he,pay,ha]
      change P.gap (after a) none + _ = P.prize (after a) _ at h
      cases hu : a.add <;>
        simp only [after,ha,hu,Option.or,selected,List.filterMap_cons,prize] at h ⊢ <;> linarith

end Marks
end SAP.Cells
