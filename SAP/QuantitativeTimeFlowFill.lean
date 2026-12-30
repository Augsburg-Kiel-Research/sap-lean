/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowLinks
public import SAP.QuantitativeTimeFlowProgram

@[expose] public section

/-! Computing each expanded path by a single polynomially bounded scan. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

variable [DecidableEq A]

theorem HasFlow.part (h : HasFlow e F) (hg : HasStore e F g)
    (hs : HasEnd e F s) (ht : HasEnd e F t) :
    HasSol e F (fun x => (F x).part (g x) (s x) (t x)) := by
  apply ((HasStore.read hg hs ht).headD h.empty).congr
  intro x
  dsimp only [Flow.part]
  cases g x (s x) (t x) <;> rfl

theorem HasFlow.splice (h : HasFlow e F) (hg : HasStore e F g)
    (hs : HasEnd e F s) (hi : HasNode e F i) (hv : HasSol e F v) :
    HasSol e F (fun x => (F x).splice (g x) (s x,i x) (v x)) := by
  have hh := h.part hg hs (t := fun x => some (i x)) hi.single
  have hy : HasAnswer e (fun x => (F x).D)
      (fun x => ((F x).part (g x) (s x) (some (i x))).body) := hh.snd
  have hz : HasAnswer e (fun x => (F x).D) (fun x => (v x).body) := hv.snd
  apply (((hh.fst.append (hi.cons hv.fst))).pair (join h.timed.data hy hz)).congr
  intro x
  simp only [Flow.sol,Flow.splice,Layers.bridge,List.map_append,List.map_cons]
  rfl

open Turing.MultiTapeTM

theorem HasFlow.fill (h : HasFlow e F) (hg : HasStore e F g)
    (hSafe : ∀ x, ∃ r, (F x).L.Safe r (g x)) (hs : HasEnd e F s) (ht : HasEnd e F t)
    (hl : HasNodes e F l) : HasSol e F (fun x => Layers.fill (g x) (s x) (t x) (l x)) := by
  let z := fun x => (F x).ending (s x) (l x)
  let src := fun x => ((F x).stitches (s x) (l x)).reverse
  let step := fun x (u : List (F x).Stitch) => u.reverse.foldr ((F x).splice (g x))
    ((F x).part (g x) (z x) (t x))
  let row := fun x u => (F x).sol (step x u)
  let c := stepInput src e (fun x => (F x).stitch) row
  have hc : HasFlow c (fun u => F u.w) := h.pull Tick.w (Runs.input c).fst.fst
  have ha : HasEnd c (fun u => F u.w) (fun u => u.item.1) := Runs.current.fst
  have hi : HasNode c (fun u => F u.w) (fun u => u.item.2) := Runs.current.snd
  have ht' : HasStore c (fun u => F u.w) (fun u => g u.w) := hg.prior
  have hv : HasSol c (fun u => F u.w) (fun u => step u.w u.seen) := Runs.before
  have hk : Runs c (fun u => row u.w (u.seen ++ [u.item])) := by
    apply (hc.splice ht' ha hi hv).congr
    intro u
    simp only [row,step,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldr_cons]
  have hw : Scan e src (fun x => (F x).stitch) := Scan.reverse (HasNodes.stitches hl hs)

  let b := fun x => bits ((F x).row (g x)) + bits (0:ℚ)
  have hb : Bound e b := hg.size.add (.const _)
  have hm := h.solLimit hb (((Scan.count hw).bound.add (.const 1)).mul
    (h.timed.times.bound.add (.const 1)))
  have he : Runs e (fun x => row x (src x)) := by
    refine Scan.fold hw row (h.part hg (HasNodes.ending hl hs) ht) hk hm ?_
    intro x u hu
    obtain ⟨r,hr⟩ := hSafe x
    have hh : (F x).Compact (b x) (g x) := by
      intro i j y hy
      obtain ⟨hn,ha⟩ := (F x).compact_of_safe hr i j y hy
      exact ⟨hn,fun k => (ha k).trans (Nat.le_add_right _ _)⟩
    obtain ⟨hn,ha⟩ := (F x).fold_bound _ _ hh (Nat.le_add_left _ _) (z x) (t x) u.reverse
    refine (F x).sol_bits _ _ _ (hn.trans (Nat.mul_le_mul_right _ ?_)) ha
    simpa using hu.length_le
  apply he.congr
  intro x
  simp only [row,step,src,z,List.reverse_reverse,Flow.fill_eq]

end Low

end SAP.Runtime
