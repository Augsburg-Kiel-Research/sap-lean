/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeDrawing

@[expose] public section

/-! # Computing private windows and the geometric menu -/
namespace SAP.Runtime
open Contact

open Drawing Dissection


variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (Place (D x).X)}

abbrev placeRead (l : ∀ x, List (Place (D x).X)) (e : Ω → R) :=
  read l e (fun x => (D x).contact.point)

theorem HasPlaces.item :
    HasPlace (placeRead (D := D) l e) (fun u => D u.w) (fun u => u.item) := Runs.item _ _ _

theorem HasPlaces.mark (hd : HasInput e D) :
    HasWindow (placeRead (D := D) l e) (fun u => mark (D u.w).tag u.item) := by
  have hp := HasPlaces.item (D := D) (l := l) (e := e)
  have ht := hp.time hd.capture
  exact ht.pair (ht.pair (hp.center.pair hp.center))

theorem HasPlaces.rect (h : HasPlaces e D l) (hd : HasInput e D) :
    HasWindow (placeRead (D := D) l e) (fun u => rect (l u.w) (D u.w).tag u.item) := by
  have hp := HasPlaces.item (D := D) (l := l) (e := e)
  have hu : HasInput (placeRead (D := D) l e) (fun u => D u.w) := hd.capture
  have start := (hu.clock hp.job.start).cast
  have stop := (hu.clock hp.job.stop).cast.sub (.const 1)
  have lo := hp.bot.add h.radius.capture
  have hi := hp.top.sub h.radius.capture
  apply (start.pair (stop.pair (lo.pair hi))).congr
  intro u
  simp only [Drawing.rect,u.mem,↓reduceDIte]
  rfl

theorem HasPlaces.post (h : HasPlaces e D l) (hd : HasInput e D) :
    HasWindow (placeRead (D := D) l e) (fun u => post (l u.w) (D u.w).tag u.item) := by
  have hp := HasPlaces.item (D := D) (l := l) (e := e)
  have ht := hp.time hd.capture
  have lo := (hp.bot.add h.radius.capture).min (hp.job.height.div (.const 2))
  have hi := hp.top.sub h.radius.capture
  apply (ht.pair (ht.pair (lo.pair hi))).congr
  intro u
  simp only [Drawing.post,u.mem,↓reduceDIte]
  rfl

theorem HasPlaces.frame (h : HasPlaces e D l) :
    HasDisk e (fun x => (D x).contact) (fun x => frame (l x)) :=
  (Scan.toSet h).pair (HasSet.empty (a := fun x => (D x).contact.point))

theorem exclude_pairs {s t : ∀ x, List (Finset (Place (D x).X))}
    (h : HasRegions e (fun x => (D x).contact) s)
    (k : HasRegions e (fun x => (D x).contact) t) :
    HasDisks e (fun x => (D x).contact) (fun x => Trace.pairs exclude (s x) (t x)) := by
  let c := read s e (fun x => (D x).contact.region)
  let d := read (fun u => t u.w) c (fun u => (D u.w).contact.region)
  have hu : HasRegion c (fun u => (D u.w).contact) (fun u => u.item) := Runs.item _ _ _
  have hs : HasRegion d (fun u => (D u.w.w).contact) (fun u => u.w.item) := hu.capture
  have ht : HasRegion d (fun u => (D u.w.w).contact) (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind h
  apply Scan.mapTo k.capture
  exact (HasSet.diff hs ht).pair ht

theorem HasPlaces.disks (h : HasPlaces e D l) (hd : HasInput e D) (k b m d : ℕ) :
    HasDisks e (fun x => (D x).contact)
      (fun x => (menu (l x) (D x).tag k b m d).disks) := by
  have marked := HasPoints.windows h (fun x => Drawing.mark (D x).tag)
    (HasPlaces.mark (l := l) hd)
  have body := HasPoints.windows h (fun x => Drawing.rect (l x) (D x).tag) (h.rect hd)
  have bar := HasPoints.windows h (fun x => Drawing.post (l x) (D x).tag) (h.post hd)
  apply Scan.cons _ h.frame
  exact exclude_pairs (D := D) (marked.unions k) ((body.union bar).unions b)

theorem HasPlaces.solve (h : HasPlaces e D l) (hd : HasInput e D) (k b m d : ℕ) :
    HasAnswer e D (fun x => (menu (l x) (D x).tag k b m d).solve
      (Contact.data (D x).X) (Drawing.frame (l x))) :=
  menu_solve (P := fun x => (D x).contact)
    (M := fun x => menu (l x) (D x).tag k b m d)
    hd h (h.disks hd k b m d) h.frame m d (fun _ => rfl) (fun _ => rfl)

end SAP.Runtime
