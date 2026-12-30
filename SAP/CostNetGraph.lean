/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNetDP

@[expose] public section

/-! Convert additive rewards into losses relative to a longest
continuation. No table of optimal continuations is assumed as input. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}
variable [DecidableEq S] {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {p : ∀ x, List (P x).E}
    {r : ∀ x, Network.Row (P x).σ (P x).E}

variable {m : Ω → ℕ} (T : ∀ x, Schedule (P x).D.X (m x))

theorem HasNet.fee (h : HasNet e P) (hl : HasJobs e (fun x => (P x).D) (fun x => (T x).ids))
    (hi : HasJob e (fun x => (P x).D) i) (hs : HasNetVertex e P s)
    {a : ∀ x, (P x).E} (ha : HasStep e P a) :
    Runs e (fun x => (P x).N.fee (T x) (i x) (s x) (a x)) := by
  have ht := Scan.after hl.rev (i := i) (fun x => (P x).D.job_inj) hi
  obtain ⟨hd,hv,_⟩ := h.info id (Runs.input e) (a := a) ha
  exact (Runs.const 0).max (((h.value (Scan.cons ht hi) hs).sub hv).sub (h.value ht hd))

theorem HasNet.arena (h : HasNet e P) (hl : HasJobs e (fun x => (P x).D) (fun x => (T x).ids)) :
    HasArena e (fun x => (P x).arena (T x)) where
  data := h.data
  start := h.start
  vertices := h.vertices
  edges p r k i s hi hs := by
    have hu := h.base p k
    have he := h.edges p k (i := i) (s := s) hi hs
    let L := fun x => (P (p x)).N.edges (i x) (s x)
    let d := read L r (fun x => (P (p x)).edge)
    have hd : HasNet d (fun u => P (p u.w)) := hu.capture
    have ha : HasStep d (fun u => P (p u.w)) (fun u => u.item) := Runs.item _ _ _
    have hj : HasJob d (fun u => (P (p u.w)).D) (fun u => i u.w) := Runs.capture hi
    have hv : HasNetVertex d (fun u => P (p u.w)) (fun u => s u.w) := Runs.capture hs
    have ht := hd.fee (fun u => T (p u.w)) (hl.base (p := p) k).capture hj hv ha
    apply Scan.mapTo he
    exact ha.pair ht
  info p _ k a ha := by
    have he := h.info p k (a := fun x => (a x).1) ha.fst
    exact ⟨he.1,(Runs.const 0).max ha.snd,he.2.2⟩

end SAP.Runtime
