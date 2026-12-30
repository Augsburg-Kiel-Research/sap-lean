/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostSuffix

@[expose] public section

/-! Tests on a suffix summary are applied at the preceding transition. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → Observer S F V}

variable {i : ∀ x, (P x).G.D.Label} {s : ∀ x, (P x).joint.σ}
    {a : ∀ x, (P x).joint.E} {v : ∀ x, (P x).ν} {z : ∀ x, Option (P x).ν}

theorem HasColumns.both {k : Ω → ℕ} {f g : ∀ x, Fin (k x) → Bool}
    (h : HasColumns e f) (j : HasColumns e g) (hk : Runs e k) :
    HasColumns e (fun x c => f x c && g x c) := by
  let d := read (fun x => List.finRange (k x)) e (fun _ i => i.val)
  have hf : HasColumns d (fun u => f u.w) := h.capture
  have hg : HasColumns d (fun u => g u.w) := j.capture
  have hv : Runs d (fun u => u.item.val) := Runs.item _ _ _
  apply hk.columns
  exact (hf.apply (i := fun u => u.item) hv).and (hg.apply (i := fun u => u.item) hv)

theorem HasObserver.labels (h : HasObserver e P)
    (ha : HasArcKey e (fun x => (P x).joint) a) :
    HasSite e (fun x => (P x).joint) (fun x => (P x).joint.G.dst (a x)) ∧
    Runs e (fun x => (P x).joint.G.reward (a x)) ∧
    HasColumns e (fun x => (P x).joint.G.limit (a x)) ∧
    HasColumns e (fun x => (P x).joint.G.allowed (a x)) := by
  have hi : HasJob e (fun x => (P x).G.D) (fun x => (a x).1) := ha.fst
  have he : HasArcKey e (fun x => (P x).G) (fun x => (a x).2.1) := ha.snd.fst
  have hv : Runs e (fun x => (P x).obs (a x).2.2) := ha.snd.snd
  obtain ⟨hd,hv',hl,ho⟩ := h.chart.info id (Runs.input e) he
  have ht := (h.step id (Runs.input e) (v := fun x => (a x).2.2) hi he hv).2
  exact ⟨hd.pair hv.single,hv',hl,ho.both ht h.cols⟩

theorem HasObserver.joint [DecidableEq V] (h : HasObserver e P) :
    HasChart e (fun x => (P x).joint) where
  data := h.chart.data
  start := h.chart.start.pair (Runs.const [])
  vertices := h.vertices
  accept p _ q _ hs := (h.base p q).accept hs
  edges p _ q _ _ hi hs := (h.base p q).edges hi hs
  info p _ q _ ha := (h.base p q).labels ha

end SAP.Runtime
