/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeClock

@[expose] public section

/-! Executing tagged placements from the fixed-cell dynamic program. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open Cells
variable {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {s : ∀ x, Finset (D x).Label} {p : ∀ x, Uniform.Slot (D x).X.capacity}
open Fixed.Config
variable {k : Ω → ℕ} {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}
    {c : ∀ x, Fin (k x)} {lo : ∀ x, Fin (k x) → ℚ}

theorem partition (h : HasConfig e D C) (hc : Runs e (fun x => (c x).val)) :
    HasJobs e D (fun x => (C x).group (c x)) := by
  let r := Runtime.read (fun x => (C x).T.ids) e (fun x => (D x).job)
  have hh : HasPicks r (fun u => D u.w) (fun u => (C u.w).witness) := h.witness.capture
  apply Scan.filter h.ids
  apply (hh.mem (c := fun u => c u.w) HasJobs.item hc.capture).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,pair_iff (C u.w).witness_ok.1.1]

theorem fixed_positions (h : HasConfig e D C) (hb : HasColumns e lo)
    (hr : ∀ x, Ready (D x).X (C x).η (lo x) (C x).width (C x).group
      (assigns (C x).witness)) :
    HasAnswer e D (fun x => ⟨(C x).answer,(C x).positions (lo x)⟩) := by
  let r := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hc : Runs r (fun u => u.item.val) := Runs.item _ _ _
  have hs : HasConfig r (fun u => D u.w) (fun u => C u.w) := h.capture
  have ht : HasColumns r (fun u => lo u.w) := hb.capture
  have hg : HasBoxes e D (fun x => List.finRange (k x)) lo (fun x => (C x).width)
      (fun x => (C x).group) := by
    refine Scan.map h.cols.finRange _ ?_
    exact (partition hs (c := fun u => u.item) hc).boxData
      (ht.apply (i := fun u => u.item) hc) (hs.width.apply (i := fun u => u.item) hc)
  exact hg.answer h.data h.eta (fun x => (C x).accuracy) (fun x => (C x).upper)
    hr (fun _ => List.mem_finRange)

theorem Timing.tiny (h : Timing e D T) (hs : Jobs e D s)
    (hp : Runs e (fun x => (p x).w)) (hl : Runs e (fun x => (p x).lo)) :
    HasAnswer e D (fun x => Uniform.tiny (T x) (p x) (s x)) := by
  let cfg := fun x => Uniform.config (T x) (p x) (s x)
  have hc : HasConfig e D cfg := h.config hs hp
  have hlo : HasColumns e (fun x (_ : Fin 1) => (p x).lo) :=
    (Runs.const 1).columns _ hl.capture
  apply fixed_positions hc.best hlo
  intro x
  apply (cfg x).best.ready _ (fun _ => (p x).bottom)
  · rw [(cfg x).best_parameters.1]
    exact fun _ => (p x).top
  · exact fun _ _ he => (he (Subsingleton.elim _ _)).elim

end Low

end SAP.Runtime
