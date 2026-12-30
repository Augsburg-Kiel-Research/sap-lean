/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeListLex

@[expose] public section

/-! Addresses and reservations carried by the route edges. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Path.Sweep
set_option synthInstance.maxSize 512
attribute [local instance 2100] Finset.decidableDforallFinset
attribute [local instance] Path.Board.choiceOrder

abbrev EdgeCode := ℕ × ℚ × List ChoiceCode

def vector (D : Source) : Edge D.Label ↪ EdgeCode :=
  ⟨fun v => (time v,level v,listCode (mark D) (ofLex (ofLex v).2).2),by
    intro v w h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    exact ofLex.injective (Prod.ext h₁ (ofLex.injective (Prod.ext h₂
      ((listCode (mark D)).injective h₃))))⟩

abbrev HasEdge (e : Ω → R) (D : Ω → Source) (v : ∀ x, Edge (D x).Label) :=
  Runs e (fun x => vector (D x) (v x))
abbrev Edges (e : Ω → R) (D : Ω → Source) (V : ∀ x, Finset (Edge (D x).Label)) :=
  HasSet e (fun x => vector (D x)) V
abbrev visitE (e : Ω → R) (D : Ω → Source) (V : ∀ x, Finset (Edge (D x).Label)) :=
  setRead V e (fun x => vector (D x))

variable {v w : ∀ x, Edge (D x).Label}
    {V : ∀ x, Finset (Edge (D x).Label)} {k : ∀ x, (D x).Label → Bool}
    {u : ∀ x, Finset (Choice (D x))} {r : Ω → Finset ℚ}

theorem Edges.item :
    HasEdge (visitE e D V) (fun u => D u.w) (fun u => u.item) := HasSet.item

theorem HasEdge.time (h : HasEdge e D v) :
    Runs e (fun x => Path.Sweep.time (v x)) := h.fst

theorem HasEdge.level (h : HasEdge e D v) :
    Runs e (fun x => Path.Sweep.level (v x)) := h.snd.fst

theorem HasEdge.live (h : HasEdge e D v) :
    Choices e D (fun x => Path.Sweep.live (v x)) := Scan.toSet h.snd.snd

theorem HasEdge.src (h : HasEdge e D v) (ht : Timing e D T) :
    Choices e D (fun x => Path.Sweep.src (T x) (v x)) := by
  let c := visitC e D (fun x => Path.Sweep.live (v x))
  have hg : Timing c (fun u => D u.w) (fun u => T u.w) := ht.capture
  exact HasSet.filter h.live _ ((hg.first.apply Choices.item.job).ltN h.time.capture)

theorem HasEdge.dst (h : HasEdge e D v) (ht : Timing e D T) :
    Choices e D (fun x => Path.Sweep.dst (T x) (v x)) := by
  let c := visitC e D (fun x => Path.Sweep.live (v x))
  have hg : Timing c (fun u => D u.w) (fun u => T u.w) := ht.capture
  exact HasSet.filter h.live _ (h.time.capture.ltN (hg.last.apply Choices.item.job))

theorem HasEdge.reward (h : HasEdge e D v) (ht : Timing e D T) :
    Runs e (fun x => Path.Sweep.reward (T x) (v x)) := by
  let c := visitC e D (fun x => Path.Sweep.live (v x))
  have hg : Timing c (fun u => D u.w) (fun u => T u.w) := ht.capture
  exact HasSet.sum (HasSet.filter h.live _ ((hg.first.apply Choices.item.job).equal h.time.capture))
    _ Choices.item.job.profit

end Low

end SAP.Runtime
