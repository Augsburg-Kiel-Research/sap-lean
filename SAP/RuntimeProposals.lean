/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTable

@[expose] public section

/-! # Computing all states and rule proposals for fixed menu limits -/
namespace SAP.Runtime
open Dissection Turing.MultiTapeTM
set_option synthInstance.maxSize 2048
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {e : Ω → R} {P : Ω → Stock A}

theorem Scan.subsets {I : Ω → Type} [∀ x, DecidableEq (I x)]
    {a : ∀ x, I x ↪ A} {l : ∀ x, List (I x)}
    (h : Scan e l (fun x => a x)) (k : ℕ) :
    Scan e (fun x => Dissection.subsets (l x) k) (fun x => pack (a x)) := by
  induction k with
  | zero => exact (Runs.const [[]]).congr fun _ => by simp [Dissection.subsets]
  | succ k ih =>
    let ls := fun x => Dissection.subsets (l x) k
    let c := read ls e (fun x => pack (a x))
    have ht : HasSet c (fun u => a u.w) (fun u => u.item) := Runs.item _ _ _
    have hl : Scan c (fun u => l u.w) (fun u => a u.w) := h.capture
    let d := read (fun u => l u.w) c (fun u => a u.w)
    have hs : HasSet d (fun u => a u.w.w) (fun u => u.w.item) := ht.capture
    simp only [Dissection.subsets]
    apply Scan.bind ih
    apply Scan.cons _ ht
    apply Scan.mapTo hl
    exact HasSet.insert hs (i := fun u => u.item) (Runs.item _ _ _)

abbrev HasDisk (e : Ω → R) (P : Ω → Stock A) (p : ∀ x, Disk (P x).I) :=
  Runs e (fun x => (P x).disk (p x))

variable {s t : ∀ x, Region (P x).I} {p : ∀ x, Disk (P x).I}
    {d : ∀ x, Finset (Disk (P x).I)}

omit [DecidableEq A] in
theorem HasDisk.inside (h : HasDisk e P p) :
    HasRegion e P (fun x => (p x).inside) := h.fst

omit [DecidableEq A] in
theorem HasDisk.boundary (h : HasDisk e P p) :
    HasRegion e P (fun x => (p x).boundary) := h.snd

theorem HasDisk.index (h : HasDisk e P p) (k : HasRegion e P s) :
    HasRegion e P (fun x => index (P x).C.ok (p x) (s x)) := by
  let c := setRead (fun x => (p x).inside) e (fun x => (P x).point)
  have hi : HasPoint c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have hs : HasRegion c (fun u => P u.w) (fun u => s u.w) := k.capture
  let d := setRead (fun u => s u.w) c (fun u => (P u.w).point)
  have hj : HasPoint d (fun u => P u.w.w) (fun u => u.item) := HasSet.item
  have hk : HasPoint d (fun u => P u.w.w) (fun u => u.w.item) := hi.capture
  apply HasSet.filter h.inside
  apply HasSet.forallMem hs
  exact hj.ok hk

theorem HasDisk.child (h : HasDisk e P p) (k : HasRegion e P s) (g : HasRegion e P t) :
    HasRegion e P (fun x => child (P x).C.ok (p x) (s x) (t x)) :=
  h.index (HasSet.inter (HasSet.union k g) h.boundary)

theorem HasRegion.cut (h : HasRegion e P s) (k : HasRegion e P t)
    (g : HasSet e (fun x => (P x).disk) d) :
    HasRule e P (fun x => cut (P x).C.ok (s x) (t x) (d x)) := by
  let c := setRead d e (fun x => (P x).disk)
  have hp : HasDisk c (fun u => P u.w) (fun u => u.item) := HasSet.item
  have hs : HasRegion c (fun u => P u.w) (fun u => s u.w) := h.capture
  have ht : HasRegion c (fun u => P u.w) (fun u => t u.w) := k.capture
  exact k.pair (HasSet.image g (fun x p => child (P x).C.ok p (s x) (t x))
    (b := fun x => (P x).region) (hp.child hs ht))

variable {M : ∀ x, Menu (P x).I}

theorem menu_states (hp : HasDisks e P (fun x => (M x).disks))
    (hs : HasRegions e P (fun x => (M x).lists)) :
    HasRegions e P (fun x => (M x).states (P x).C.ok) := by
  let c := read (fun x => (M x).disks) e (fun x => (P x).disk)
  let d := read (fun u => (M u.w).lists) c (fun u => (P u.w).region)
  have hb : HasDisk c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : HasDisk d (fun u => P u.w.w) (fun u => u.w.item) := hb.capture
  have ha : HasRegion d (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind hp
  apply Scan.mapTo hs.capture
  exact ht.index ha

theorem menu_proposals (hp : HasDisks e P (fun x => (M x).disks))
    (hs : HasRegions e P (fun x => (M x).lists))
    (hg : Scan e (fun x => (M x).parts) (fun x => pack (P x).disk)) :
    HasOffers e P (fun x => (M x).proposals (P x).C.ok) := by
  let c := read (fun x => (M x).disks) e (fun x => (P x).disk)
  let d := read (fun u => (M u.w).lists) c (fun u => (P u.w).region)
  let f := read (fun u => (M u.w.w).lists) d (fun u => (P u.w.w).region)
  let g := read (fun u => (M u.w.w.w).parts) f (fun u => pack (P u.w.w.w).disk)
  have hb : HasDisk c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have ht : HasDisk d (fun u => P u.w.w) (fun u => u.w.item) := hb.capture
  have ha : HasRegion d (fun u => P u.w.w) (fun u => u.item) := Runs.item _ _ _
  have hz : HasRegion f (fun u => P u.w.w.w) (fun u => u.item) := Runs.item _ _ _
  have hv : HasRegion g (fun u => P u.w.w.w.w) (fun u => u.w.item) := hz.capture
  have hw : HasRegion g (fun u => P u.w.w.w.w) (fun u => u.w.w.item) := ha.capture.capture
  have hu : HasSet g (fun u => (P u.w.w.w.w).disk) (fun u => u.item) := Runs.item _ _ _
  apply Scan.bind hp
  apply Scan.bind hs.capture
  apply Scan.bind hs.capture.capture
  apply Scan.mapTo hg.capture.capture.capture
  exact (ht.index ha).capture.capture.pair (hw.cut hv hu)

theorem menu_solve (h : HasInput e (fun x => (P x).D))
    (hi : HasPoints e P (fun x => (M x).ids))
    (hp : HasDisks e P (fun x => (M x).disks))
    (hr : HasDisk e P p) (k b : ℕ)
    (hk : ∀ x, (M x).cap = k) (hb : ∀ x, (M x).degree = b) :
    HasAnswer e (fun x => (P x).D) (fun x => (M x).solve (P x).C (p x)) := by
  have hs : HasRegions e P (fun x => (M x).lists) :=
    (Scan.subsets hi k).congr fun x => by simp [Menu.lists,hk,Stock.region]
  have hg : Scan e (fun x => (M x).parts) (fun x => pack (P x).disk) :=
    (Scan.subsets hp b).congr fun x => by simp [Menu.parts,hb]
  exact (menu_proposals (M := M) hp hs hg).optimize (menu_states (M := M) hp hs) hr.inside h

end SAP.Runtime
