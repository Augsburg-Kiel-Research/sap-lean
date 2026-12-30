/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePaint

@[expose] public section

/-! # The two joint beam constructions -/
namespace SAP.Runtime
open Contact Contact.Drawing Joint


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (Place (D x).X)} {p : ∀ x, Place (D x).X}
    {w : ∀ x, (D x).Label → Bool} {r : Ω → ℚ}

theorem HasPlace.zone (h : HasPlace e D p) (hw : HasTab e D w) (B : ℚ) (hr : Runs e r) :
    Runs e (fun x => zone B (r x) (w x) (p x)) :=
  (hw.apply h.job).and ((((Runs.const (2*B)).mul h.job.height).lt h.bot).conj
    (h.top.le hr))

theorem HasPlace.beam (h : HasPlace e D p) (hd : HasInput e D) (hw : HasTab e D w)
    (B : ℚ) (hr : Runs e r) (d : Bool) (hl : HasPlaces e D l) (hp : ∀ x, p x ∈ l x) :
    Runs e (fun x => ((beam B (r x) (w x) d (hp x)).lo,(beam B (r x) (w x) d (hp x)).hi)) := by
  have zone := h.zone hw B hr
  have lo := h.bot.add hl.radius
  have hi := h.top.sub hl.radius
  have half := h.job.height.div (.const 2)
  have bar := (lo.min half).pair hi
  have full := (lo.min half).pair ((hd.capacity.sub half).max hi)
  have joined := (hw.apply h.job).test.branch full bar
  cases d
  · have below := (((Runs.const (2*B)).mul h.job.height).min lo).pair hi
    apply (zone.test.branch below joined).congr
    intro x
    simp only [Joint.beam,Bool.false_eq_true,ite_false]
    split_ifs <;> rfl
  · have above := lo.pair (hr.max hi)
    apply (zone.test.branch above joined).congr
    intro x
    simp only [Joint.beam,ite_true]
    split_ifs <;> rfl

theorem HasPlace.jointLabel (h : HasPlace e D p) (hd : HasInput e D) (hw : HasTab e D w)
    (B : ℚ) (hr : Runs e r) (d : Bool) (hl : HasPlaces e D l) (hp : ∀ x, p x ∈ l x)
    (hs : ∀ x, ∃ i, (p x).val.2.2 = (D x).X.start i) :
    HasPane e (fun x => Joint.label B (r x) (w x) d (D x).tag (l x) (p x)) := by
  have ht := h.time hd
  have hs₁ := (hd.clock h.job.start).cast
  have hs₂ := (hd.clock h.job.stop).cast.sub (.const 1)
  have lo := h.bot.add hl.radius
  have hi := h.top.sub hl.radius
  have eq (x : Ω) := Joint.body_eq B (r x) (w x) d (D x).tag (hp x) (hs x)
  constructor
  · apply (ht.pair (ht.pair (h.center.pair h.center))).congr
    intro x
    simp only [Joint.label,Pane.mark]
    split <;> rfl
  · apply (hs₁.pair (hs₂.pair (lo.pair hi))).congr
    intro x
    simp only [(eq x).1]
    rfl
  · apply (ht.pair (ht.pair (h.beam hd hw B hr d hl hp))).congr
    intro x
    simp only [(eq x).2]
    rfl

theorem HasPlaces.jointSolve (h : HasPlaces e D l) (hd : HasInput e D) (hw : HasTab e D w)
    (B : ℚ) (hr : Runs e r) (d : Bool)
    (hs : ∀ x, ∀ p ∈ l x, ∃ i, p.val.2.2 = (D x).X.start i) (k b m cap : ℕ) :
    HasAnswer e D (fun x => Joint.solve (l x) B (r x) (w x) d (D x).tag k b m cap) := by
  let c := placeRead (D := D) l e
  have hi : HasPlace c (fun u => D u.w) (fun u => u.item) := HasPlaces.item
  have hl : HasPlaces c (fun u => D u.w) (fun u => l u.w) := h.capture
  have hv : HasTab c (fun u => D u.w) (fun u => w u.w) := hw.capture
  apply HasPoints.solve h hd (fun x => Joint.label B (r x) (w x) d (D x).tag (l x))
    _ k ((m+1)*b) cap m
  exact hi.jointLabel hd.capture hv B hr.capture d hl (fun u => u.mem)
    (fun u => hs _ _ u.mem)

end SAP.Runtime
