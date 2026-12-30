/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Windows

@[expose] public section

/-! A disk is specified by the windows containing the marked points of
its interior and the walls of its boundary. Subtract the boundary after
testing the points. The resulting list need not recognize simple polygons. -/
namespace SAP.Contact.Drawing
open Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))

def frame : Disk (Place X) :=
  ⟨L.toFinset,∅,disjoint_empty_right _⟩

def exclude (a b : Finset (Place X)) : Disk (Place X) :=
  ⟨a \ b,b,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'⟩

def menu (k B cap degree : ℕ) : Menu (Place X) where
  ids := L
  disks := frame L :: Trace.pairs exclude
    (Trace.unions (traces L (mark tag)) k) (Trace.unions (touches L tag) B)
  cap := cap
  degree := degree

def count (n k B : ℕ) :=
  ((n+1)^4+1)^k * (((n+1)^4 * (n+1)^4)+1)^B + 1

theorem disk_count (k B cap degree : ℕ) :
    (menu L tag k B cap degree).disks.length = count L.length k B := by
  simp only [menu,List.length_cons,Trace.count,Trace.unions_count,touches,traces,
    Trace.boxes_count,count]

def Represented (p : Disk (Place X)) (k B : ℕ) :=
  ∃ (bs : List Window) (ws : List Wall), bs.length ≤ k ∧ ws.length ≤ B ∧
    (∀ i, i ∈ p.boundary ↔ ∃ w ∈ ws, hits L tag w i) ∧
    (∀ i, i ∈ p.inside ↔ (i ∈ L ∧ ∃ b ∈ bs, b.on (time tag i) (center i)) ∧
      i ∉ p.boundary)

theorem present {p : Disk (Place X)} {k B cap degree : ℕ}
    (h : Represented L tag p k B) :
    p ∈ (menu L tag k B cap degree).disks := by
  obtain ⟨bs,ws,hb,hw,ew,eb⟩ := h
  obtain ⟨inside,hi,ei⟩ := Trace.unions_complete bs hb
    (fun b i => i ∈ L ∧ b.on (time tag i) (center i)) (mark_complete L tag)
  obtain ⟨edge,he,ee⟩ := Trace.unions_complete ws hw (hits L tag) (touches_complete L tag)
  have bd : p.boundary = edge := Finset.ext fun i => (ew i).trans (ee i).symm
  have ins : p.inside = inside \ edge := by
    ext i
    rw [eb,bd,mem_sdiff,ei]
    exact and_congr_left fun _ => ⟨fun ⟨a,b,c,d⟩ => ⟨b,c,a,d⟩,fun ⟨b,c,a,d⟩ => ⟨a,b,c,d⟩⟩
  have eq : p = exclude inside edge := by
    cases p
    simp only [exclude] at ins bd ⊢
    cases bd
    cases ins
    rfl
  rw [eq]
  exact List.mem_cons_of_mem _ (Trace.pair hi he)

end SAP.Contact.Drawing
