/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTraces

@[expose] public section

/-! # Constructing the actual candidate placements of the third algorithm -/
namespace SAP.Runtime
open Contact

namespace Source

variable (D : Source)

abbrev contact : Stock ℚ where
  D := D
  I := Place D.X
  C := Contact.data D.X
  note p := p.val.2.2
  inj := by
    intro i j h k l
    exact Subtype.ext (Prod.ext h (Prod.ext k l))

def rawPoint (p : Raw D.Label) := (D.job p.1,p.2)

theorem candidate_eq (ids : List D.Label) (S G : List ℚ) :
    (candidates D.X ids S G).map D.contact.point =
      ((raw D.X ids S G).filter (good D.X)).map D.rawPoint := by
  unfold candidates
  induction raw D.X ids S G with
  | nil => rfl
  | cons p l ih =>
    by_cases h : good D.X p <;> simp [h,ih]
    rfl

end Source

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}
    {l : ∀ x, List (D x).Label} {i : ∀ x, (D x).Label}
    {S G : Ω → List ℚ}

theorem HasJob.address (h : HasJob e D i) (hd : HasInput e D) (hs : Runs e S) (hg : Runs e G) :
    Runs e (fun x => address (D x).X (S x) (G x) (i x)) := by
  apply Runs.append (hg.append hs)
  apply Runs.select hs
  exact (hd.capacity.capture.sub Runs.slot).sub h.height.capture

theorem HasJobs.raw (h : HasJobs e D l) (hd : HasInput e D)
    (hs : Runs e S) (hg : Runs e G) :
    Scan e (fun x => raw (D x).X (l x) (S x) (G x)) (fun x => (D x).rawPoint) := by
  let c := read l e (fun x => (D x).job)
  let a := fun u : Cursor l => address (D u.w).X (S u.w) (G u.w) u.item
  let d := read a c (fun _ q => q)
  let f := read (fun u => l u.w.w) d (fun u => (D u.w.w).job)
  have hi : HasJob c (fun u => D u.w) (fun u => u.item) := HasJobs.item
  have hj : HasJob f (fun u => D u.w.w.w) (fun u => u.item) := HasJobs.item
  have hb : Runs d (fun u => u.item) := Runs.slot
  apply Scan.bind h
  apply Scan.bind (hi.address hd.capture hs.capture hg.capture).records
  apply Scan.mapTo h.capture.capture
  exact hi.capture.capture.pair (hb.capture.pair hj.start)

theorem HasJobs.candidates (h : HasJobs e D l) (hd : HasInput e D)
    (hs : Runs e S) (hg : Runs e G) :
    HasPoints e (fun x => (D x).contact)
      (fun x => candidates (D x).X (l x) (S x) (G x)) := by
  let c := read (fun x => Contact.raw (D x).X (l x) (S x) (G x)) e (fun x => (D x).rawPoint)
  have hr := Runs.input c
  have hi : HasJob c (fun u => D u.w) (fun u => u.item.1) := hr.snd.fst
  have hb : Runs c (fun u => u.item.2.1) := hr.snd.snd.fst
  have ht : Runs c (fun u => u.item.2.2) := hr.snd.snd.snd
  have check := ((Runs.const 0).le hb).conj
    (((hb.add hi.height).le hd.capacity.capture).conj (hi.active ht))
  exact ((h.raw hd hs hg).filter (fun x => good (D x).X) check).congr
    fun x => ((D x).candidate_eq _ _ _).symm

end SAP.Runtime
