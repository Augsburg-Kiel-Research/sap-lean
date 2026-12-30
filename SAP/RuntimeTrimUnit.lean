/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimMerge

@[expose] public section

/-! # The narrow-band transitions and their anchored job -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}


variable {c : ∀ x, (P x).σ} {u : Ω → ℚ}

theorem HasBook.onlyJob (h : HasBook e P) (hi : HasJob e (fun x => (P x).D) i) (hl : Runs e l) :
    HasAnswer e (fun x => (P x).D) (fun x => ⟨{i x},fun _ => l x⟩) := by
  apply h.data.tab
  let c := read (fun x => (P x).D.ids) e (fun x => (P x).D.job)
  have hc : HasJob c (fun u => (P u.w).D) (fun u => u.item) := HasJobs.item
  exact ((hc.eq hi.capture).congr (by intro u; simp)).pair hl.capture

theorem HasBook.along (h : HasBook e P) (hi : HasJob e (fun x => (P x).D) i)
    (hl : Runs e l) (hu : Runs e u) (hr : Runs e r)
    (ha : HasMark e P a) (hb : HasMark e P b) (hc : HasMark e P c) :
    HasPieces e P (fun x =>
      ((P x).survey.options (l x) (u x) (a x) (b x)).flatMap fun t =>
      ((P x).survey.options (u x) (r x) (b x) (c x)).map fun s =>
        ⟨(P x).survey.join t s,⟨{i x},fun _ => l x⟩⟩) := by
  let d := read (fun x => (P x).survey.options (l x) (u x) (a x) (b x)) e (fun x => (P x).path)
  have hd : HasBook d (fun t => P t.w) := h.capture
  have ht : HasWord d (fun t => P t.w) (fun t => t.item) := Runs.item _ _ _
  have hs := hd.options hu.capture hr.capture hb.capture hc.capture
  apply (h.options hl hu ha hb).bind
  apply hs.mapTo
  exact (hd.capture.join ht.capture (Runs.item _ _ _)).pair (h.onlyJob hi hl).capture.capture

theorem HasBook.one (h : HasBook e P) (hr : Runs e roof)
    (hi : HasJob e (fun x => (P x).D) i) (hu : Runs e u) (hv : Runs e r)
    (ha : HasMark e P a) (hc : HasMark e P c) :
    HasPieces e P (fun x => Narrow.one (P x).survey (P x).D.X (P x).test
      (roof x) (i x) (u x) (r x) (a x) (c x)) := by
  let d := read (fun x => (P x).survey.states) e (fun x => (P x).key)
  have hd : HasBook d (fun t => P t.w) := h.capture
  have hb : HasMark d (fun t => P t.w) (fun t => t.item) := Runs.item _ _ _
  have hl := hu.sub hi.height
  have hp := (h.test hi hl ha).test.capture.conj
    ((hd.test hi.capture hu.capture hb).test.conj
      (((hv.lt hr).imp (h.test hi hv hc).test.compl).capture))
  have ht := hd.along hi.capture hl.capture hu.capture hv.capture ha.capture hb hc.capture
  apply h.states.bind
  apply (hp.branch ht (.const [])).congr
  intro t
  dsimp only
  split <;> rfl

theorem HasBook.unit (h : HasBook e P) (hr : Runs e roof)
    (hi : HasJob e (fun x => (P x).D) i) (hu : Runs e u) (hv : Runs e r) :
    HasMatrix e P (fun x => Narrow.unit (P x).survey (P x).D.X (P x).test
      (roof x) (i x) (u x) (r x)) := by
  apply h.tabulate
  exact h.capture.one hr.capture hi.capture hu.capture hv.capture
    (Runs.item _ _ _).fst (Runs.item _ _ _).snd

end Low
end SAP.Runtime
