/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostLive

@[expose] public section

/-! The viability computation retains a sublist of the original vertex list. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Chart S F}

variable {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {v : ∀ x, List (P x).σ}

variable [DecidableEq S]

theorem HasChart.live (h : HasChart e P) (hl : HasJobs e (fun x => (P x).D) l) :
    Scan e (fun x => (P x).G.live (l x)) (fun x => (P x).key) := by
  let L := fun x => (l x).reverse
  let state := fun x (u : List (P x).D.Label) => ((P x).G.live u.reverse).map (P x).key
  let d := stepInput L e (fun x => (P x).D.job) state
  have hh : Runs d (fun u => state u.w (u.seen ++ [u.item])) := by
    have hu : HasChart d (fun u => P u.w) := h.base Tick.w (Runs.input _).fst.fst
    have hr : Scan d (fun u => (P u.w).G.live u.seen.reverse)
        (fun u => (P u.w).key) := Runs.before
    have hi : HasJob d (fun u => (P u.w).D) (fun u => u.item) := Runs.current
    exact (hu.nextLayer (l := fun u => u.seen.reverse) hr hi).congr fun _ => by simp [state]
  have hb := (Scan.count h.vertices).bound.mul
    (((PolyBounded.const 2).mul h.vertices.size).add (.const 1))
  apply (Scan.fold (Scan.reverse hl) state h.finalLayer hh hb ?_).congr
  · intro x; simp [state]
  intro x u _
  apply bits_map ((P x).G.live_size u.reverse)
  intro t ht
  exact bits_mem (List.mem_map_of_mem ((P x).G.covered t) (f := (P x).key))

variable {m : Ω → ℕ} (T : ∀ x, Schedule (P x).D.X (m x))

theorem HasChart.nexts (h : HasChart e P)
    (hl : HasJobs e (fun x => (P x).D) (fun x => (T x).ids))
    (hi : HasJob e (fun x => (P x).D) i) (hs : HasSite e P s) :
    Scan e (fun x => (P x).G.nexts (T x) (i x) (s x)) (fun x => (P x).edge) := by
  have ht := Scan.after hl.rev (i := i) (fun x => (P x).D.job_inj) hi
  exact Scan.filter (h.edges id (Runs.input e) hi hs) _ (h.endTest (i := i) (s := s) (h.live ht))

theorem HasChart.arcs (h : HasChart e P)
    (hl : HasJobs e (fun x => (P x).D) (fun x => (T x).ids))
    (hi : HasJob e (fun x => (P x).D) i) (hs : HasSite e P s) :
    HasRoute e (fun x => (P x).net (T x)) (fun x => ((P x).G.network (T x)).edges (i x) (s x)) := by
  have hn := h.nexts T hl hi hs
  have hm := hn.map (fun x a => [(P x).edge a]) (Runs.item _ _ _).single
  apply (((Scan.count hn).equal (.const 0)).branch (Runs.const [[]]) hm).congr
  intro x
  simp only [Chart.net,Diagram.network]
  cases (P x).G.nexts (T x) (i x) (s x) <;> simp [singletonKey,List.map_map,Function.comp_def]

end SAP.Runtime
