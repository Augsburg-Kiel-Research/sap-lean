/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelRead

@[expose] public section

/-!
# The product of the two scans

A pair of first blocked edges decides each point query of a task
meeting the cut and lying between the two extreme lifetimes.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows Time
variable {ι : Type}

structure Scene (ι : Type) where
  l : State ι
  r : State ι
  t : ℚ
  e : Option (Tile ι)
  f : Option (Tile ι)
  j : ι
  k : ι
  x : ℚ
  y : ℚ
  d : Zone

namespace Scene
variable [LinearOrder ι] [Fintype ι] (A : Scene ι) (X : Instance ι) (all : Finset ι)

abbrev Mark (ι : Type) := Option (Tile ι) × Option (Tile ι)
abbrev Route (ι : Type) := List (Tile ι) × List (Tile ι)

def p := min A.x A.y
def q := max A.x A.y

def left : Channel ι := ⟨A.p,A.q,A.d,A.x,A.j⟩
def right : Channel ι := ⟨A.p,A.q,A.d,A.y,A.k⟩

def L := A.left.tape X all (course X).back A.l A.e
def R := A.right.tape X all (course X) A.r A.f

def D := (A.left.survey (A.L X all)).product (A.right.survey (A.R X all))

def start : Mark ι := (A.left.initial (A.L X all),A.right.initial (A.R X all))
def finish : Mark ι := (A.left.final (A.L X all),A.right.final (A.R X all))

def margin := X.capacity + (A.L X all).span + (A.R X all).span

def relevant (i : ι) := i ∈ all ∧ X.Active i A.t ∧
  X.start A.j ≤ X.start i ∧ X.stop i ≤ X.stop A.k

instance (i : ι) : Decidable (A.relevant X all i) := by unfold relevant; infer_instance

def test : Test ι (Mark ι) := fun i z m =>
  decide (A.relevant X all i ∧ 0 ≤ z ∧ z ≤ A.left.extent X ∧
    (∀ e ∈ m.1, ¬ meets X i e) ∧ (∀ e ∈ m.2, ¬ meets X i e))

def line (w : Route ι) := w.1.reverse ++ w.2

structure Correct : Prop where
  left : A.left.Correct X
  right : A.right.Correct X
  cut : (course X).back.start A.l A.e = (course X).start A.r A.f
  time : ((course X).back.start A.l A.e).1 = A.t
  range : A.l.1 < A.r.1
  first : A.l.1 ≤ X.start A.j
  last : X.stop A.k ≤ A.r.1
  j : X.Active A.j A.t
  k : X.Active A.k A.t

def Complete (w : Route ι) :=
  (A.D X all).Path (-A.margin X all) (A.margin X all) (A.start X all) (A.finish X all) w

variable {A X all} {w : Route ι}

theorem Complete.walk (h : A.Complete X all w) :
    (A.L X all).Walk A.e none w.1 ∧ (A.R X all).Walk A.f none w.2 :=
  ⟨A.left.walk (A.L X all) h.1,A.right.walk (A.R X all) h.2⟩

theorem Complete.edges (h : A.Complete X all w) :
    (∀ e ∈ w.1, e ∈ A.left.list X all) ∧ (∀ e ∈ w.2, e ∈ A.right.list X all) :=
  ⟨h.walk.1.mem,h.walk.2.mem⟩

theorem Complete.traces (h : A.Complete X all w) :
    (course X).back.Journey ((course X).back.start A.l A.e) A.l w.1 ∧
    (course X).Journey ((course X).start A.r A.f) A.r w.2 :=
  ⟨Map.decode h.walk.1,Map.decode h.walk.2⟩

theorem Complete.realized (h : A.Complete X all w) (hc : A.Correct X) :
    Realized X all A.l A.r (line w) := by
  have hh : (course X).Journey A.l ((course X).back.start A.l A.e) w.1.reverse :=
    h.traces.1.reverse
  rw [hc.cut] at hh
  have ht := hh.append h.traces.2
  apply assemble ht (nonempty ht hc.range)
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact (List.mem_filter.mp (h.edges.1 _ (List.mem_reverse.mp he))).1
  · exact (List.mem_filter.mp (h.edges.2 _ he)).1

theorem pay (A : Scene ι) (X : Instance ι) (all : Finset ι) (w : Route ι) :
    (A.D X all).pay w = toll X (line w) := by
  change (A.left.survey _).pay _ + (A.right.survey _).pay _ = _
  rw [Channel.pay_eq,Channel.pay_eq]
  simp [Tape.pay,L,R,Channel.tape,Map.tape,toll,line]

end Scene
end SAP.Quantitative.Trim
