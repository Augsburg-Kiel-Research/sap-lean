/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotLoad

@[expose] public section

/-!
# Single-slot mark trials

A new assignment must reach a chosen mark. Mark and gap rewards are
kept in full. Only the fractional body rewards incur a loss.
-/
namespace SAP.Quantitative.Path.Slots
open Finset Cells

structure Trial (ι E : Type) (m : ℕ) where
  choices : List E
  all : ∀ e, e ∈ choices
  time : E → Fin m
  allow : E → Bool
  permit : ι → Bool
  gain : E → ℚ
  gap : Option E → Option E → ℚ

structure Result (ι E : Type) where
  marks : List E
  body : Answer ι

namespace Trial
variable {ι E : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (P : Trial ι E m) (k : ℕ)

def cells (lo w : Fin k → ℚ) : Cells.Board (data T) m k where
  T := clock T
  grid := []
  permit := fun _ _ => false
  lo := lo
  width := w

def marks : Cells.Marks (clock T) E k where
  marks := P.choices
  all := P.all
  label e := point (P.time e)
  openAt _ _ := true
  usable := P.allow
  permit j := Sum.elim P.permit (fun _ => false) (ofLex j)
  gain := P.gain
  gap := P.gap

def Ordered (es : List E) :=
  (∀ e ∈ es, P.allow e = true) ∧ es.Pairwise (fun e f => (P.time e).val < (P.time f).val)

def Eligible (es : List E) (i : ι) :=
  P.permit i = true ∧ ∃ e ∈ es, Sweep.Here T i (P.time e).val

def prize : Option E → List E → ℚ
  | e,[] => P.gap e none
  | e,f::es => P.gap e (some f) + P.gain f + prize (some f) es

theorem prize_eq (e : Option E) (es : List E) :
    (marks T P k).prize e es = P.prize e es := by
  induction es generalizing e with
  | nil => rfl
  | cons f es ih => rw [Cells.Marks.prize,prize,ih]; rfl

theorem allowed (es : List E) (i : ι) (c : Fin k) :
    (marks T P k).offered es (orig i) c ↔ Eligible T P es i :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun _ _ _ => rfl⟩⟩

theorem dummy (es : List E) (t : Fin m) (c : Fin k) :
    ¬ (marks T P k).offered es (point t) c := fun h => Bool.false_ne_true h.1

structure Valid (lo w : ℚ) (b : Result ι E) : Prop where
  ordered : P.Ordered b.marks
  permission : ∀ i ∈ b.body.tasks, Eligible T P b.marks i
  fit : X.Valid b.body
  bounds : ∀ i ∈ b.body.tasks, lo ≤ b.body.addr i ∧ b.body.addr i + X.height i ≤ lo + w

variable [LinearOrder ι] [Fintype ι] [DecidableEq E]

def project (b : Cells.Marks.Result (Label ι m) E k) : Result ι E :=
  ⟨b.marks,⟨assigned (back b.cell),fun i => b.addr (orig i)⟩⟩

omit [DecidableEq E] [LinearOrder ι] in
theorem project_spec (lo w : ℚ) {b : Cells.Marks.Result (Label ι m) E 1}
    (h : (marks T P 1).Valid (cells T 1 (fun _ => lo) (fun _ => w)) b) :
    Valid T P lo w (project 1 b) ∧ (data T).value (assigned b.cell) =
      X.value (project 1 b).body.tasks := by
  have he : assigned b.cell = (assigned (back b.cell)).map orig := by
    apply assigned_eq
    intro t
    cases hh : b.cell (point t) with
    | none => rfl
    | some c => exact (dummy T P _ b.marks t c (h.permission _ _ hh)).elim
  have hx (i : ι) (hi : i ∈ (project 1 b).body.tasks) : ∃ c, b.cell (orig i) = some c :=
    Option.isSome_iff_exists.mp (mem_filter.mp hi).2
  refine ⟨⟨h.sequence,?_,?_,?_⟩,by rw [he,value]; rfl⟩
  · intro i hi
    obtain ⟨c,hc⟩ := hx i hi
    exact (allowed T P 1 _ _ c).mp (h.permission _ _ hc)
  · have hf := h.fits
    rw [he] at hf
    exact Slots.project T hf
  · intro i hi
    obtain ⟨c,hc⟩ := hx i hi
    exact h.bounds _ _ hc

variable (lo w η : ℚ) (hb : (cells T 1 (fun _ => lo) (fun _ => w)).Bounds)
    (hη : 0 < η) (h1 : η ≤ 1/32)

def solve := project 1 ((marks T P 1).solve _ hb η hη h1)

theorem solve_spec :
    let b := solve T P lo w η hb hη h1
    Valid T P lo w b ∧
    ∀ es, P.Ordered es → ∀ x, Fractional X (fun _ : Fin 1 => w) η x →
      (∀ i c, 0 < x i c → Eligible T P es i) →
      P.prize none es + (1-11*η)*fractionalValue X x ≤
        P.prize none b.marks + X.value b.body.tasks := by
  obtain ⟨hv,hs⟩ := (marks T P 1).solve_spec _ hb η hη h1
  obtain ⟨hv',he⟩ := project_spec T P lo w hv
  refine ⟨hv',?_⟩
  intro es ho x hx hm
  have hh := hs es ho (extend m x) (fractional T hx) (by
    intro j c hj
    rcases Slots.cases j with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · exact (allowed T P 1 _ _ c).mpr (hm i c hj)
    · exact False.elim (lt_irrefl (0:ℚ) hj))
  erw [prize_eq T P 1,prize_eq T P 1,profit,he] at hh
  exact hh

end Trial
end SAP.Quantitative.Path.Slots
