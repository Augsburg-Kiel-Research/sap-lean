/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSlotOutput

@[expose] public section

/-! A task can consult the finite record of its arrival slot, also when several input tasks start simultaneously. -/
namespace SAP.Cells

structure Arrival (ι E ν : Type) (k : ℕ) where
  states : List ν
  covered : ∀ s, s ∈ states
  observe : E → ν
  allow : ι → ν → Fin k → Bool

namespace Arrival
open SlotGraph Quantitative.Path.Slots Quantitative.Path.Sweep

variable {ι σ E ν : Type} {X : Instance ι} {m k : ℕ}
    (T : Schedule X m) (P : SlotGraph ι σ E m k 0) (B : Arrival ι E ν k)

def machine : Reverse (Label ι m) (Arc ι σ E) (Option ν) k where
  states := none :: B.states.map some
  covered s := by cases s <;> simp [B.covered]
  last := none
  back _ e x := Sum.elim (fun _ => x) (fun f => some (B.observe f)) e
  test _ e x c := Sum.elim (fun u => x.elim false (fun r => B.allow u.1 r c)) (fun _ => false) e

def admit (i : ι) (c : Fin k) (es : List E) :=
  P.allow i c ∧
  ((es.dropWhile fun e => decide ((P.time e).val < T.first i)).head?).elim false
    (fun e => B.allow i (B.observe e) c) ∧
  ∀ e ∈ es, Here T i (P.time e).val → P.offer e c

theorem before (i : ι) (c : Fin k) (e : E) (es : List E)
    (h : (P.time e).val < T.first i) :
    B.admit T P i c (e::es) ↔ B.admit T P i c es := by
  have hn : ¬Here T i (P.time e).val := fun a => h.not_ge a.1
  simp [admit,hn,h]

theorem summary {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ}
    (h : P.diagram.Route xs s es) :
    B.machine.summary xs es = (read es).head?.map B.observe := by
  induction xs generalizing s es with
  | nil => cases es <;> first | contradiction | rfl
  | cons a xs ih =>
    obtain ⟨e,_,es,rfl,hr⟩ := P.diagram.advance h
    cases e with
    | inl v => exact ih hr
    | inr e => rfl

variable [DecidableEq ι] [DecidableEq σ] [DecidableEq ν]

theorem permission {i : ι} {c : Fin k} {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ}
    (h : P.diagram.Route xs s es) (hi : orig i ∈ xs)
    (ho : xs.Pairwise (fun i j => key T i ≤ key T j)) :
    B.machine.permits (schedule T) P.diagram (orig i) c xs es = true ↔
      B.admit T P i c (read es) := by
  induction xs generalizing s es with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho
    by_cases hia : orig i = a
    · subst a
      obtain ⟨ys,rfl,hr⟩ := P.arriving h
      have hl (e : E) (he : e ∈ read ys) : T.first i ≤ (P.time e).val := by
        have hx := ha _ (P.point_of_edge hr e he)
        change 2*T.first i ≤ 2*(P.time e).val+1 at hx
        omega
      rw [Reverse.head _ _ _ hr,P.reserves T,B.summary P hr]
      have hd : (read ys).dropWhile (fun e => decide ((P.time e).val < T.first i)) = read ys := by
        cases hh : read ys with
        | nil => rfl
        | cons e es =>
          have he := (hl e (by simp [hh])).not_gt
          simp [he]
      change (P.allow i c ∧ ((read ys).head?.map B.observe).elim false
        (fun r => B.allow i r c)) ∧ _ ↔ B.admit T P i c (read ys)
      rw [admit,hd,and_assoc]
      have he : ((read ys).head?.map B.observe).elim false (fun r => B.allow i r c) =
          (read ys).head?.elim false (fun e => B.allow i (B.observe e) c) := by
        cases (read ys).head? <;> rfl
      rw [he]
      exact and_congr_right (fun _ => and_congr_right fun _ =>
        ⟨fun h e he h' => h e he h'.2,fun h e he h' => h e he ⟨hl e he,h'⟩⟩)
    · have hix := (List.mem_cons.mp hi).resolve_left hia
      rcases Quantitative.Path.Slots.cases a with ⟨a,rfl⟩ | ⟨t,rfl⟩
      · obtain ⟨ys,rfl,hr⟩ := P.arriving h
        rw [Reverse.tail _ _ _ hia]
        exact ih hr hix hb
      · obtain ⟨e,he,ys,rfl,hr⟩ := P.tick h
        have hx := ha _ hix
        change 2*t.val+1 ≤ 2*T.first i at hx
        have hh : (P.time e).val < T.first i := by rw [P.timestamp _ _ _ he]; omega
        rw [Reverse.tail _ _ _ hia,ih hr hix hb]
        exact (B.before T P _ _ e _ hh).symm

theorem no_point {t : Fin m} {c : Fin k} {xs : List (Label ι m)}
    {es : List (Arc ι σ E)} {s : σ} (h : P.diagram.Route xs s es) (ht : point t ∈ xs) :
    ¬ B.machine.permits (schedule T) P.diagram (point t) c xs es := by
  induction xs generalizing s es with
  | nil => contradiction
  | cons a xs ih =>
    by_cases hta : point t = a
    · subst a
      obtain ⟨e,he,ys,rfl,hr⟩ := P.tick h
      rw [Reverse.head _ _ _ hr]
      exact fun he => Bool.false_ne_true he.1.1
    · obtain ⟨a',_,ys,rfl,hr⟩ := P.diagram.advance h
      rw [Reverse.tail _ _ _ hta]
      exact ih hr ((List.mem_cons.mp ht).resolve_left hta)

end Arrival

end SAP.Cells
