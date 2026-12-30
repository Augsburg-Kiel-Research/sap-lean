/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeCopies

@[expose] public section

/-! # Window data for both outer variants -/
namespace SAP.Runtime
open Contact

open Drawing Outer
set_option synthInstance.maxSize 2048



variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (Place (D x).X)} {p : ∀ x, Copy (D x).X}

theorem HasCopy.label (h : HasCopy e D p) (hd : HasInput e D) (hl : HasPlaces e D l)
    (far : Bool) (hm : ∀ x, (p x).1 ∈ l x)
    (hs : ∀ x, ∃ i, (p x).1.val.2.2 = (D x).X.start i) :
    HasPane e (fun x => Outer.label (l x) (D x).tag far (p x)) := by
  have hp := h.place
  have ht := hp.time hd
  have start := (hd.clock hp.job.start).cast
  have stop := (hd.clock hp.job.stop).cast.sub (.const 1)
  have lo := hp.bot.add hl.radius
  have hi := hp.top.sub hl.radius
  have body := start.pair (stop.pair (lo.pair hi))
  have half := hp.job.height.div (.const 2)
  have full := ht.pair (ht.pair ((lo.min half).pair ((hd.capacity.sub half).max hi)))
  have extra := ht.pair (ht.pair
    (lo.pair ((hp.job.height.outerCeiling.div (.const 2)).max hi)))
  have eq (x : Ω) := Outer.body_eq (D x).tag far (i := p x) (hm x) (hs x)
  constructor
  · apply (ht.pair (ht.pair (hp.center.pair hp.center))).congr
    intro x
    simp only [Outer.label,Pane.mark]
    split <;> rfl
  · apply body.congr
    intro x
    simp only [(eq x).1]
    rfl
  · cases far
    · apply (h.extra.test.branch body full).congr
      intro x
      simp only [(eq x).2,Outer.post]
      split <;> rfl
    · apply (h.extra.test.branch extra full).congr
      intro x
      simp only [(eq x).2,Outer.post]
      split <;> rfl

theorem HasPlaces.outerSolve (h : HasPlaces e D l) (hd : HasInput e D)
    (hs : ∀ x, ∀ p ∈ l x, ∃ i, p.val.2.2 = (D x).X.start i)
    (far : Bool) (k b d cap : ℕ) :
    HasAnswer e D (fun x => Outer.solve (l x) (D x).tag far k b d cap) := by
  let c := read (fun x => Outer.pool (l x) far) e (fun x => (D x).copies.point)
  have hi : HasCopy c (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _
  have hl : HasPlaces c (fun u => D u.w) (fun u => l u.w) := h.capture
  apply HasPoints.solve (h.pool far) hd (fun x => Outer.label (l x) (D x).tag far)
    _ k ((d+1)*b) cap d
  exact hi.label hd.capture hl far (fun u => ((Outer.member u.item).mp u.mem).1)
    (fun u => hs _ _ ((Outer.member u.item).mp u.mem).1)

end SAP.Runtime
