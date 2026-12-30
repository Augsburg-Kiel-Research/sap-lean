/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CarvedPlan

@[expose] public section

/-! A connected pair of rectangular windows. The second window will
serve as a private segment. It may extend in either direction. -/
namespace SAP.Contact.Drawing

structure Pane where
  rect : Window
  post : Window
  x : ℚ
  y : ℚ
  body : rect.on x y
  bar : post.on x y

namespace Pane
open Finset Dissection
def on (a : Pane) (x y : ℚ) := a.rect.on x y ∨ a.post.on x y
def mark (a : Pane) : Window := ⟨singletonSpan a.x,singletonSpan a.y⟩

variable {α : Type} [DecidableEq α] (L : List α) (F : α → Pane)

def hits (w : Wall) (i : α) := i ∈ L ∧ ∃ x y, w.on x y ∧ (F i).on x y

def touches := Trace.pairs (· ∪ ·) (traces L fun i => (F i).rect) (traces L fun i => (F i).post)

theorem mark_complete (b : Window) :
    ∃ t ∈ traces L (fun i => (F i).mark), ∀ p, p ∈ t ↔ p ∈ L ∧ b.on (F p).x (F p).y := by
  obtain ⟨s,h,e⟩ := traces_complete L (fun i => (F i).mark) b
  refine ⟨s,h,fun p => ?_⟩
  rw [e]
  simp only [mark,Window.on,single]
  exact and_congr_right fun _ => ⟨by rintro ⟨x,y,k,rfl,rfl⟩; exact k,fun k =>
    ⟨_,_,k,rfl,rfl⟩⟩

theorem touches_complete (w : Wall) :
    ∃ t ∈ touches L F, ∀ p, p ∈ t ↔ hits L F w p := by
  obtain ⟨s,h,e⟩ := traces_complete L (fun i => (F i).rect) w.box
  obtain ⟨u,k,d⟩ := traces_complete L (fun i => (F i).post) w.box
  refine ⟨s ∪ u,Trace.pair h k,fun p => ?_⟩
  rw [mem_union,e,d]
  simp only [Wall.box_on,hits,on]
  constructor
  · rintro (⟨hp,x,y,hx,hy⟩|⟨hp,x,y,hx,hy⟩)
    · exact ⟨hp,x,y,hx,.inl hy⟩
    · exact ⟨hp,x,y,hx,.inr hy⟩
  · rintro ⟨hp,x,y,hx,hy|hy⟩
    · exact .inl ⟨hp,x,y,hx,hy⟩
    · exact .inr ⟨hp,x,y,hx,hy⟩

def frame : Disk α :=
  ⟨L.toFinset,∅,disjoint_empty_right _⟩

def exclude (a b : Finset α) : Disk α :=
  ⟨a \ b,b,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'⟩

def menu (k B cap degree : ℕ) : Menu α where
  ids := L
  disks := frame L :: Trace.pairs exclude
    (Trace.unions (traces L (fun i => (F i).mark)) k) (Trace.unions (touches L F) B)
  cap := cap
  degree := degree

def count (n k B : ℕ) :=
  ((n+1)^4+1)^k * (((n+1)^4 * (n+1)^4)+1)^B + 1

theorem disk_count (k B cap degree : ℕ) :
    (menu L F k B cap degree).disks.length = count L.length k B := by
  simp only [menu,List.length_cons,Trace.count,Trace.unions_count,touches,traces,
    Trace.boxes_count,count]

def Represented (p : Disk α) (k B : ℕ) :=
  ∃ (bs : List Window) (ws : List Wall), bs.length ≤ k ∧ ws.length ≤ B ∧
    (∀ i, i ∈ p.boundary ↔ ∃ w ∈ ws, hits L F w i) ∧
    (∀ i, i ∈ p.inside ↔ (i ∈ L ∧ ∃ b ∈ bs, b.on (F i).x (F i).y) ∧
      i ∉ p.boundary)

theorem present {p : Disk α} {k B cap degree : ℕ}
    (h : Represented L F p k B) :
    p ∈ (menu L F k B cap degree).disks := by
  obtain ⟨bs,ws,hb,hw,ew,eb⟩ := h
  obtain ⟨inside,hi,ei⟩ := Trace.unions_complete bs hb
    (fun b i => i ∈ L ∧ b.on (F i).x (F i).y) (mark_complete L F)
  obtain ⟨edge,he,ee⟩ := Trace.unions_complete ws hw (hits L F) (touches_complete L F)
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

end Pane
end SAP.Contact.Drawing
