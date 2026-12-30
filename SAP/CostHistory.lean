/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostWalk
public import SAP.CostBackward

@[expose] public section

/-! The forward trace has one record per round. Each state and action
in a record comes from the explicit input to the policy. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}
variable {Ω : Type*} {R : Type} [Code R] [Code S] [Code J] [Code H]
    {e : Ω → R} {P : Ω → Book S J H}

abbrev HasHistory (e : Ω → R) (P : Ω → Book S J H) (l : ∀ x, (P x).History) :=
  Scan e l (fun x => (P x).record)

abbrev HasPlay (e : Ω → R) (P : Ω → Book S J H) (a : ∀ x, (P x).Play) :=
  Runs e (fun x => (P x).record (a x))

namespace Book
variable (B : Book S J H)

theorem card_bits {m : B.Round} (hm : m ∈ B.stages) {t : B.σ} {a : B.Choice}
    (ha : a ∈ leaves (m t)) : bits (B.card a) ≤ bits B.frames := by
  have hc : bits (B.card a) ≤ bits (B.menu (m t)) := bits_mem (List.mem_map_of_mem ha)
  have he : bits (B.key t,B.menu (m t)) ≤ bits (B.frame m) :=
    bits_mem (List.mem_map_of_mem (B.cover t) (f := fun s => (B.key s,B.menu (m s))))
  have hf : bits (B.frame m) ≤ bits B.frames := bits_mem (List.mem_map_of_mem hm)
  rw [bits_pair] at he
  omega

def pathSize := B.stages.length * (2*(2*bits B.frames+1+1)+1)

theorem path_bits {l : List B.Round} (hl : l <+: B.stages) (s : B.σ) :
    bits ((B.prefixPath s l).map B.record) ≤ B.pathSize := by
  apply bits_map ((B.path_length s _).le.trans hl.length_le)
  intro p hp
  obtain ⟨m,hm,t,ha⟩ := B.path_mem s hp
  have hc := B.card_bits (hl.subset hm) ha
  rw [record,bits_pair]
  have hb : bits p.2 = 1 := by cases p.2 <;> rfl
  omega

end Book

theorem Available.pathSize (h : Available e P) :
    Bound e (fun x => (P x).pathSize) :=
  (Scan.count h.steps).bound.mul
    (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul h.frames.size).add
      (.const 1)).add (.const 1))).add (.const 1))

variable {a : ∀ x, (P x).Play} {l : ∀ x, (P x).History} {s : ∀ x, (P x).σ}

theorem decide_apply {A : Type} (f : Bool → A) (d : Bool) :
    (if d then f true else f false) = f d := by cases d <;> rfl

theorem HasPlay.next (h : HasPlay e P a) :
    Runs e (fun x => (P x).key ((a x).1.next (a x).2)) := by
  apply (h.snd.test.branch h.fst.snd.fst.fst h.fst.snd.fst.snd).congr
  intro x
  exact decide_apply (fun d => (P x).key ((a x).1.next d)) (a x).2

theorem HasHistory.here (h : HasHistory e P l) (k : Runs e (fun x => (P x).key (s x))) :
    Runs e (fun x => (P x).key ((P x).here (s x) (l x))) := by
  let d := Runtime.read l e (fun x => (P x).record)
  have hc : HasPlay d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply ((Scan.map h (fun x a => (P x).key (a.1.next a.2)) hc.next).headD k).congr
  intro x
  dsimp only [Book.here]
  cases l x <;> rfl

end SAP.Runtime.Policy
