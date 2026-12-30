/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostCommon
public import SAP.CostScore

@[expose] public section

/-! Collect all rewards and probabilities once, before the backward pass. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}

def fees (cards : List (Card S J H)) :=
  cards.flatMap fun a => [a.1.1,a.1.2.1,a.1.2.2]

def inputs (r : Line S) (frames : List (Frame S J H)) : List ℚ :=
  r.map Prod.snd ++ frames.flatMap fun f => f.flatMap fun b => fees b.2

variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

theorem inputTime {r : Ω → Line S} {frames : Ω → List (Frame S J H)}
    (hr : Runs e r) (hf : Runs e frames) :
    Runs e (fun x => inputs (r x) (frames x)) := by
  apply (hr.select (fun _ => Prod.snd) Runs.slot.snd).append
  apply hf.selectMany
  apply Runs.slot.selectMany
  apply Runs.slot.snd.selectMany
  exact Runs.slot.fst.fst.cons (Runs.slot.fst.snd.fst.cons Runs.slot.fst.snd.snd.single)

namespace Book
variable (B : Book S J H)
def pool := inputs B.start B.frames

omit [Code S] [Code J] [Code H] in
theorem terminal_in (s : B.σ) : B.terminal s ∈ B.pool := by
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr
    ⟨_,List.mem_map.mpr ⟨s,B.cover s,rfl⟩,rfl⟩,rfl⟩

omit [Code S] [Code J] [Code H] in
theorem enters {m : B.Round} (hm : m ∈ B.stages) (s : B.σ) {a : B.Choice}
    (ha : a ∈ leaves (m s)) {q : ℚ}
    (hq : q ∈ [a.reward,Coin.prob a.z true,Coin.prob a.z false]) : q ∈ B.pool := by
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨m,hm,rfl⟩,
    List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨s,B.cover s,rfl⟩,
      List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,hq⟩⟩⟩

omit [Code S] [Code J] [Code H] in
theorem costs {m : B.Round} (hm : m ∈ B.stages) (s : B.σ) :
    (m s).costs (modulus B.pool) (2^digits B.pool) := by
  suffices hh : ∀ v : B.Move, leaves v ⊆ leaves (m s) →
      v.costs (modulus B.pool) (2^digits B.pool) from hh (m s) (by simp)
  intro v
  induction v with
  | one a =>
    intro h
    have ha := h (show a ∈ leaves (.one a) from List.mem_cons_self)
    exact ⟨B.valid m hm s a ha,common (B.enters hm s ha List.mem_cons_self),
      fun d => (common (B.enters hm s ha (q := Coin.prob a.z d) (by cases d <;> simp))).den⟩
  | fork v w iv iw =>
    intro h
    exact ⟨iv (fun _ hi => h (List.mem_append.mpr (.inl hi))),
      iw (fun _ hi => h (List.mem_append.mpr (.inr hi)))⟩

end Book
end SAP.Runtime.Policy
