/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimHistory

@[expose] public section

/-! # Extending a near-origin route by one body and checking the recorded jobs -/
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

variable {k : ℕ} {grid : Ω → List ℚ} {m : ∀ x, (P x).Moment}
    {ys : ∀ x, (P x).Diary} {c : ∀ x, (P x).σ}


theorem HasMoment.next (hm : HasMoment e P m) (k : ℕ)
    (hi : HasJob e (fun x => (P x).D) i) (hl : Runs e l) (hc : HasMark e P c)
    (grid : Ω → List ℚ) (roof : Ω → ℚ) (b : ∀ x, (P x).σ) :
    HasMoment e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).next
      (m x) (i x) (l x) (c x)) := by
  apply hl.pair
  apply hc.pair
  apply HasSet.filter (HasSet.insert hm.seen hi)
  exact hl.capture.le ((Runs.const (k:ℚ)).mul Jobs.item.height)

theorem HasBook.ready (h : HasBook e P) (k : ℕ) (hr : Runs e roof)
    (hm : HasMoment e P m) (hi : HasJob e (fun x => (P x).D) i) (hl : Runs e l)
    (ha : HasMark e P a) (hc : HasMark e P c)
    (grid : Ω → List ℚ) (b : ∀ x, (P x).σ) :
    Runs e (fun x => decide (((P x).logbook (grid x) k (roof x) (b x)).ready
      (m x) (i x) (l x) (a x) (c x))) := by
  have hw := hl.sub hi.height
  exact (hm.seen.has hi).compl.conj ((hm.atY.le hw).conj ((hl.le hr).conj
    ((hl.le ((Runs.const (k:ℚ)).mul hi.height)).conj
      ((h.test hi hw ha).test.conj (h.test hi hl hc).test))))

theorem HasBook.extend (h : HasBook e P) (hi : HasJob e (fun x => (P x).D) i)
    (hl : Runs e l) (hv : HasWord e P v) (hw : HasWord e P w) (hp : HasPiece e P p)
    (grid : Ω → List ℚ) (k : ℕ) (roof : Ω → ℚ) (b : ∀ x, (P x).σ) :
    HasPiece e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).add
      (i x) (l x) (v x) (w x) (p x)) := by
  apply h.fill _ hp
  exact (h.join hv hw).pair (h.onlyJob hi (hl.sub hi.height))

theorem HasDiary.item :
    HasPiece (read ys e (fun x => (P x).entry)) (fun u => P u.w) (fun u => u.item.2) :=
  (Runs.item _ _ _).snd

theorem HasBook.move (h : HasBook e P) (k : ℕ) (hr : Runs e roof)
    (hm : HasMoment e P m) (hi : HasJob e (fun x => (P x).D) i) (hl : Runs e l)
    (ha : HasMark e P a) (hc : HasMark e P c) (hy : HasDiary e P ys)
    (grid : Ω → List ℚ) (b : ∀ x, (P x).σ) :
    HasPieces e P (fun x => ((P x).logbook (grid x) k (roof x) (b x)).move
      (m x) (i x) (l x) (a x) (c x) (ys x)) := by
  let G := fun x => (P x).logbook (grid x) k (roof x) (b x)
  let d := read (fun x => (G x).D.options (m x).atY (l x - (P x).D.X.height (i x))
    (m x).mark (a x)) e (fun x => (P x).path)
  let f := read (fun u : Cursor (fun x => (G x).D.options (m x).atY
    (l x - (P x).D.X.height (i x)) (m x).mark (a x)) =>
    (G u.w).D.options (l u.w - (P u.w).D.X.height (i u.w)) (l u.w) (a u.w) (c u.w))
    d (fun u => (P u.w).path)
  have hd : HasBook d (fun u => P u.w) := h.capture
  have hf : HasBook f (fun u => P u.w.w) := hd.capture
  have hx : HasWord d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hw : HasWord f (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  have ht := hy.find (hm.next k hi hl hc grid roof b)
  have hu : HasDiary f (fun u => P u.w.w) (fun u => (ys u.w.w).filter
      fun q => decide (q.1 = (G u.w.w).next (m u.w.w) (i u.w.w) (l u.w.w) (c u.w.w))) :=
    ht.capture.capture
  unfold HasPieces Scan
  simp only [History.move,apply_ite (List.map _),List.map_nil]
  apply (h.ready k hr hm hi hl ha hc grid b).branch _ (.const [])
  apply (h.options hm.atY (hl.sub hi.height) hm.mark ha).bind
  apply (hd.options (hl.sub hi.height).capture hl.capture ha.capture hc.capture).bind
  apply Scan.mapTo hu
  exact hf.capture.extend hi.capture.capture.capture hl.capture.capture.capture hx.capture.capture
    hw.capture HasDiary.item (fun u => grid u.w.w.w) k (fun u => roof u.w.w.w)
    (fun u => b u.w.w.w)

end Low
end SAP.Runtime
