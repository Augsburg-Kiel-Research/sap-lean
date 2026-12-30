/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeMixedMenu
public import SAP.CellsTimeMixedItem

@[expose] public section

/-! Computing each rank, palette, offered-cell test and the two lifetime flags. -/
namespace SAP.Runtime
open Cells


open Mixed Mixed.Controls Cells.Levels
open scoped Low
set_option synthInstance.maxSize 1024

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {P : Ω → MixedCase} {g : Ω → ℤ}
    {s t : ∀ x, (P x).State} {u : ∀ x, Fin (P x).m}
    {b : ∀ x, (P x).Arc} {f : ∀ x, (P x).Frame}
    {i : ∀ x, (P x).D.Label} {j : ∀ x, (P x).Item}
    {d : Ω → Bool} {z : ∀ x, Option (P x).Item}
    {es : ∀ x, List (P x).Arc}
    {r : ∀ x, (P x).Row} {rs : ∀ x, List (P x).Row}

theorem HasMixed.palette (h : HasMixed e P) (hg : Runs e g) :
    HasPalette e (fun x => (P x).r) (fun x => (P x).a) g :=
  h.radius.palette h.shift hg

theorem HasMixed.board (h : HasMixed e P) (hg : Runs e g) (K : ℕ)
    (hk : ∀ x, ((P x).L (g x)).k = K) :
    HasBoard e (fun x => (P x).D) (fun x => ((P x).L (g x)).board) :=
  h.schedule.board (h.palette hg) K hk

theorem HasMixArc.keep (h : HasMixArc e P b) (hp : HasMixed e P) (hg : Runs e g) :
    Runs e (fun x => ((P x).L (g x)).keep (b x)) := by
  have n := h.frame.scalar hp
  exact (((Runs.const 0).lt n).branch (n.level.group hp.shift) hp.bottom).equal hg

theorem HasMixArc.offer (h : HasMixArc e P b) (hp : HasMixed e P) (hg : Runs e g) :
    HasColumns e (fun x => ((P x).L (g x)).offer (b x)) := by
  let v := fun x => List.finRange (Tiny.palette (P x).r (P x).a (g x)).card
  let c := read v e (fun _ i => i.val)
  have hc : HasMixed c (fun y => P y.w) := hp.capture
  have hj : HasMixArc c (fun y => P y.w) (fun y => b y.w) := h.capture
  have ht := (hc.palette hg.capture).get (c := fun y : Cursor v => y.item) (Runs.item _ _ _)
  apply (hp.palette hg).count.columns
  exact ht.right.le (hj.frame.free hc ht.fst)

theorem HasMixArc.flags (h : HasMixArc e P b) (hp : HasMixed e P) (hg : Runs e g) :
    HasColumns e (fun x => ((P x).L (g x)).test (b x)) := by
  let c := read (fun _ => List.finRange 2) e (fun _ i => i.val)
  have hc : HasMixed c (fun y => P y.w) := hp.capture
  have hj : HasMixArc c (fun y => P y.w) (fun y => b y.w) := h.capture
  have hd : Runs c (fun y => direction y.item) := (Runs.item _ _ _).equal (.const 1)
  have hq := (((hg.addZ (.const 1)).first hp.shift).subZ (.const 306)).pow2
  apply (Runs.const 2).columns
  exact (hj.frame.level hc hd).lt hq.capture

end SAP.Runtime
