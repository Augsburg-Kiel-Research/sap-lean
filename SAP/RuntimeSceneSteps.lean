/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneRead

@[expose] public section

/-! # The three kinds of choices in the sweep table -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


variable {E : ∀ x, List (Scene.Step (D x).Label (m x))}
    {b : ∀ x, Scene.Step (D x).Label (m x)}
    {t : ∀ x, Scene.Record (D x).Label}
    {rs : ∀ x, List (Scene.Record (D x).Label)}
    {r : ∀ x, Scene.Region (D x).Label}
    {f : ∀ x, Scene.Frame (D x).Label}
    {F : ∀ x, Scene.Parcel (D x).Label}
    {g : Ω → ℤ} {v w : Ω → ℚ} {flag : Ω → Bool}


abbrev StepCode := Source.VertexCode × Source.VertexCode × List ℕ × List ReadingCode ×
  List BlockCode × ℚ × ParcelCode
abbrev RowCode := Source.RegionCode × Bool × ParcelCode

def Source.tile (D : Source) (m : ℕ) (b : Scene.Step D.Label m) : StepCode :=
  (D.vertex b.src,D.vertex b.dst,b.dates.map Fin.val,List.ofFn (fun t => D.reading (b.info t)),
    singletonKey D.block b.higher,b.credit,D.parcel m b.saved)

def Source.saved (D : Source) (m : ℕ) (t : Scene.Record D.Label) : RowCode :=
  (D.region t.key,t.flag,D.parcel m t.saved)

abbrev HasSweepStep (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (b : ∀ x, Scene.Step (D x).Label (m x)) :=
  Runs e (fun x => (D x).tile (m x) (b x))

abbrev HasSweepSteps (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (E : ∀ x, List (Scene.Step (D x).Label (m x))) :=
  Scan e E (fun x => (D x).tile (m x))

abbrev HasSweepRow (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (t : ∀ x, Scene.Record (D x).Label) :=
  Runs e (fun x => (D x).saved (m x) (t x))

abbrev HasSweepRows (e : Ω → R) (D : Ω → Source) (m : Ω → ℕ)
    (rs : ∀ x, List (Scene.Record (D x).Label)) :=
  Scan e rs (fun x => (D x).saved (m x))

theorem HasView.names (hf : HasView e D f) :
    Low.Jobs e D (fun x => (f x).names) := by
  have t := hf.tall.filter (fun x d => d.witness = (f x).t) (HasTall.item.witness.equal hf.t.capture)
  have s := hf.floor.filter (fun x z => z.tag.witness = (f x).t)
    (HasActor.item.tag.witness.equal hf.t.capture)
  exact (t.image (b := fun x => (D x).key) (fun _ => TallTag.id) HasTall.item.id).union
    (s.image (fun _ z => z.tag.id) HasActor.item.tag.id)

theorem HasView.pay (hf : HasView e D f) :
    Runs e (fun x => (f x).pay (D x).X) := by
  let c := setRead (fun x => (f x).names) e (fun x => (D x).key)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasSet.item
  exact hf.names.sum (fun x => (D x).X.profit) hi.profit

theorem Runs.dates {l u : Ω → ℕ} (hm : Runs e m) (hl : Runs e l) (hu : Runs e u) :
    Scan e (fun x => Scene.dates (m x) (l x) (u x)) (fun _ i => i.val) := by
  apply hm.finRange.filter
  exact (hl.capture.leN (Runs.item _ _ _)).conj ((Runs.item _ _ _).ltN hu.capture)

theorem HasScene.singleStep (h : HasScene e D J) (hg : Runs e g)
    (ht : Runs e flag) (hf : HasView e D f) :
    HasSweepStep e D m (fun x => Scene.singleStep (J x) (g x) (flag x) (f x)) := by
  have hu := hf.t.plus (.const 1)
  have hv := h.shift.sceneLevel (hg.addZ (.const 1))
  have hi := h.info hf hv
  have hs := (h.src hf).pair (hf.t.pair ht)
  have hd := (h.dst hf).pair (hu.pair (.const false))
  have hy := h.times.columns (fun x (_ : Fin (m x)) =>
    (D x).reading ((f x).info (J x).T (Scene.level (J x).a (g x+1)))) hi.capture
  have hc := h.times.columns (fun x (_ : Fin (m x)) => (D x).view (f x)) hf.capture
  exact hs.pair (hd.pair ((h.times.dates hf.t hu).pair (hy.pair
    ((Runs.const ([] : List BlockCode)).pair (hf.pay.pair (hc.pair
      (h.data.skip.pair hf.pay)))))))

theorem HasScene.gapStep (h : HasScene e D J) (hg : Runs e g) (hr : HasArea e D r) :
    HasSweepStep e D m (fun x => Scene.gapStep (J x) (g x) (r x).l (r x).v (r x).P (r x).B) := by
  let c := read (fun x => List.finRange (m x)) e (fun _ i => i.val)
  have hh : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hv := h.shift.sceneLevel (hg.addZ (.const 1))
  have hs := hr.P.pair (hr.l.pair (.const false))
  have hd := hr.B.pair (hr.v.pair (.const true))
  have hu := hr.v.subN (.const 1)
  have hf := h.blanks hr.P hr.B hr.l hr.v
  have hw := (HasSet.empty (a := fun x => (D x).key) (e := e)).pair
    (HasSet.empty (a := fun x => (D x).response))
  have ho := (hr.l.pair (hu.pair hw)).single
  have ha := h.seed id (Runs.input _) hr.l hr.v
  have hi := ha.value h.data
  have hy := h.times.columns (fun x t => (D x).reading
    ((Scene.emptyFrame (J x) (r x).l (r x).v (r x).P (r x).B t.val).info
      (J x).T (Scene.level (J x).a (g x+1))))
    (hh.info (hh.blank hr.P.capture hr.B.capture hr.l.capture hr.v.capture
      (Runs.item _ _ _)) hv.capture)
  exact hs.pair (hd.pair ((h.times.dates hr.l hr.v).pair (hy.pair
    (ho.pair (hi.pair (hf.pair (ha.pair hi)))))))

theorem HasScene.liftStep (h : HasScene e D J) (hg : Runs e g)
    (hr : HasArea e D r) (hf : HasParcel e D m F) :
    HasSweepStep e D m (fun x => Scene.liftStep (J x) (g x) (r x).l (r x).v (r x).P (r x).B (F x)) := by
  let c := read (fun x => List.finRange (m x)) e (fun _ i => i.val)
  have hh : HasScene c (fun u => D u.w) (fun u => J u.w) := h.capture
  have hn := hg.addZ (.const 1)
  have hv := h.shift.sceneLevel hn
  have hx := h.shift.cutoff hn
  have hs := hr.P.pair (hr.l.pair (.const false))
  have hd := hr.B.pair (hr.v.pair (.const true))
  have hu := hr.v.subN (.const 1)
  have hw := h.decode (hr.P.visible hx) (hr.B.visible hx) hr.l hu hn
  have ho := (hr.l.pair (hu.pair hw)).single
  have hy := h.times.columns (fun x t => (D x).reading
    (Scene.read (J x).T (r x).P (r x).B (Scene.level (J x).a (g x+1)) t.val))
    (hh.replay hr.P.capture hr.B.capture hv.capture (Runs.item _ _ _))
  exact hs.pair (hd.pair ((h.times.dates hr.l hr.v).pair (hy.pair
    (ho.pair (hf.credit.pair (hf.liftRow h.times hr.P hr.B hx))))))

end SAP.Runtime
