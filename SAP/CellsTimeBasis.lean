/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeOpen

@[expose] public section

/-! All mark addresses and cell intervals of the finite rank range can be enumerated independently of the recursive table. -/
namespace SAP.Runtime
open Cells


open Tiny

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {T : ∀ x, Schedule (D x).X (m x)}
    {r : Ω → ℚ} {a : Ω → ℕ} {g : Ω → ℤ}
    {H : ∀ x, Layer.Table (D x).Label}
    {l u : Ω → ℕ} {i : ∀ x, (D x).Label}
    {j : ∀ x, Layer.Mark (D x).Label} {js : ∀ x, List (Layer.Mark (D x).Label)}
    {v w : ∀ x, Option (Layer.Mark (D x).Label)}

namespace Source
variable (D : Source) {m : ℕ} (T : Schedule D.X m)

def arrivals :=
  (T.ids.product (List.finRange (2*trial.n+1))).map (Layer.bottom D.X)

theorem arrival_bits (j : Layer.Mark D.Label) :
    bits (Layer.bottom D.X j) ≤ bits (D.arrivals T) :=
  bits_mem (List.mem_map_of_mem (List.mem_product.mpr ⟨T.all j.1,List.mem_finRange j.2⟩))

def panels (r : ℚ) (a : ℕ) (g : ℤ) :=
  (List.finRange (palette r a g).card).map
    fun t => ((Layer.board T r a g).lo t,(Layer.board T r a g).width t)

def panelRange (r : ℚ) (a : ℕ) (s : ℕ) :=
  (consecutive (-(s:ℤ)) (s+1)).map (D.panels T r a)

theorem panel_bits (r : ℚ) (a s : ℕ) {g : ℤ} (hg : -(s:ℤ) ≤ g) (ht : g < (s:ℤ)+1)
    (t : Fin (palette r a g).card) :
    bits ((Layer.board T r a g).lo t,(Layer.board T r a g).width t) ≤
      bits (D.panelRange T r a s) := by
  have hh : g ∈ consecutive (-(s:ℤ)) (s+1) := by
    rw [← List.mem_toFinset,consecutive_set,Finset.mem_Ico]
    exact ⟨hg,ht⟩
  apply le_trans _ (bits_mem (List.mem_map_of_mem hh (f := D.panels T r a)))
  exact bits_mem (List.mem_map_of_mem (List.mem_finRange t))

end Source

theorem HasSchedule.arrivals (h : HasSchedule e D T) :
    Runs e (fun x => (D x).arrivals (T x)) := by
  let c := read (fun x => (T x).ids.product (List.finRange (2*trial.n+1))) e
    (fun x => (D x).token)
  have hj : HasToken c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.map h.tokens
  exact hj.bottom h.data.capture

theorem HasSchedule.panels (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) (hg : Runs e g) :
    Runs e (fun x => (D x).panels (T x) (r x) (a x) (g x)) := by
  let I := fun x => List.finRange (palette (r x) (a x) (g x)).card
  let q := fun x i => (Layer.index (r x) (a x) (g x) i).val
  let v := read I e (fun x i => placeCode (q x i))
  have hp : HasTinyPlace v (fun z => q z.w z.item) := Runs.item _ _ _
  apply Scan.map (hr.palette ha hg)
  exact (hp.lo h.data.capacity.capture).pair hp.width

theorem HasSchedule.panelRange (h : HasSchedule e D T) (hr : Runs e r)
    (ha : Runs e a) {s : Ω → ℕ} (hs : Runs e s) :
    Runs e (fun x => (D x).panelRange (T x) (r x) (a x) (s x)) := by
  let z := fun x => consecutive (-(s x : ℤ)) (s x+1)
  let c := read z e (fun _ i => i)
  have hc : HasSchedule c (fun u => D u.w) (fun u => T u.w) := h.capture
  apply (hs.intCast.minusZ.consecutiveZ (hs.intCast.addZ (.const 1))).select
  exact hc.panels hr.capture ha.capture Runs.slot

end SAP.Runtime
