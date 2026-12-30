/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Isolation
public import SAP.Traces

@[expose] public section

/-! Closed boxes suffice for membership of finitely many marked points.
A degenerate box is allowed, so a wall uses the same four tests. -/
namespace SAP.Contact.Drawing
open Dissection Finset
structure Window where
  x : Span
  y : Span

def singletonSpan (z : ℚ) : Span := ⟨z,z,le_rfl⟩

theorem single {x z : ℚ} : (singletonSpan x).Has z ↔ x = z :=
  ⟨fun h => le_antisymm h.1 h.2,by rintro rfl; exact ⟨le_rfl,le_rfl⟩⟩

def Window.on (b : Window) (x y : ℚ) := b.x.Has x ∧ b.y.Has y
def Wall.box : Wall → Window
  | .vertical x v => ⟨singletonSpan x,v⟩
  | .horizontal y u => ⟨u,singletonSpan y⟩

theorem Wall.box_on (w : Wall) (x y : ℚ) : w.box.on x y ↔ w.on x y := by
  cases w <;> simp only [Window.on,Wall.box,Wall.on,single,and_comm]

theorem span_test (a b : Span) :
    (∃ x, a.Has x ∧ b.Has x) ↔ b.lo ≤ a.hi ∧ -b.hi ≤ -a.lo := by
  rw [neg_le_neg_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨h.1.trans hx.2,hx.1.trans h.2⟩
  · rintro ⟨h,k⟩
    exact ⟨max a.lo b.lo,⟨le_max_left _ _,max_le a.valid h⟩,
      le_max_right _ _,max_le k b.valid⟩

variable {α : Type} [DecidableEq α] (L : List α) (f : α → Window)

def traces := Trace.boxes L (fun i => (f i).x.lo) (fun i => -(f i).x.hi)
  (fun i => (f i).y.lo) (fun i => -(f i).y.hi)

theorem traces_complete (b : Window) :
    ∃ t ∈ traces L f, ∀ i, i ∈ t ↔ i ∈ L ∧ ∃ x y, b.on x y ∧ (f i).on x y := by
  obtain ⟨s,h,e⟩ := Trace.boxes_complete L (fun i => (f i).x.lo) (fun i => -(f i).x.hi)
    (fun i => (f i).y.lo) (fun i => -(f i).y.hi) b.x.hi (-b.x.lo) b.y.hi (-b.y.lo)
  refine ⟨s,h,fun i => ?_⟩
  rw [e,← span_test,← span_test]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨⟨x,h,k⟩,⟨y,h',k'⟩⟩
    exact ⟨x,y,⟨h,h'⟩,k,k'⟩
  · rintro ⟨x,y,⟨h,h'⟩,k,k'⟩
    exact ⟨⟨x,h,k⟩,⟨y,h',k'⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))

def mark (p : Place X) : Window :=
  ⟨singletonSpan (time tag p),singletonSpan (center p)⟩

def rect (p : Place X) : Window :=
  if h : p ∈ L then ⟨Time.body X p.val.1,vertical L p h⟩ else mark tag p

def post (p : Place X) : Window :=
  if h : p ∈ L then ⟨singletonSpan (time tag p),bar L p h⟩ else mark tag p

def touches := Trace.pairs (· ∪ ·) (traces L (rect L tag)) (traces L (post L tag))

theorem mark_complete (b : Window) :
    ∃ t ∈ traces L (mark tag), ∀ p, p ∈ t ↔ p ∈ L ∧ b.on (time tag p) (center p) := by
  obtain ⟨s,h,e⟩ := traces_complete L (mark tag) b
  refine ⟨s,h,fun p => ?_⟩
  rw [e]
  simp only [mark,Window.on,single]
  exact and_congr_right fun _ => ⟨by rintro ⟨x,y,k,rfl,rfl⟩; exact k,fun k =>
    ⟨_,_,k,rfl,rfl⟩⟩

theorem touches_complete (w : Wall) :
    ∃ t ∈ touches L tag, ∀ p, p ∈ t ↔ hits L tag w p := by
  obtain ⟨s,h,e⟩ := traces_complete L (rect L tag) w.box
  obtain ⟨u,k,d⟩ := traces_complete L (post L tag) w.box
  refine ⟨s ∪ u,Trace.pair h k,fun p => ?_⟩
  rw [mem_union,e,d]
  by_cases hp : p ∈ L
  · have eq (x y) : (post L tag p).on x y ↔ OnBar tag hp x y := by
      simp only [post,dite_eq_left hp,Window.on,single,OnBar,eq_comm]
    have eq' (x y) : (rect L tag p).on x y ↔ At hp x y := by rw [rect,dite_eq_left hp]; rfl
    simp only [hp,true_and,eq,eq',Wall.box_on,hits,Shape]
    constructor
    · rintro (⟨x,y,hx,hy⟩|⟨x,y,hx,hy⟩)
      · exact ⟨trivial,x,y,hx,.inl hy⟩
      · exact ⟨trivial,x,y,hx,.inr hy⟩
    · rintro ⟨_,x,y,hx,hy|hy⟩
      · exact .inl ⟨x,y,hx,hy⟩
      · exact .inr ⟨x,y,hx,hy⟩
  · exact ⟨fun h => (h.elim (fun t => hp t.1) (fun t => hp t.1)).elim,
      fun h => (hp h.choose).elim⟩

end SAP.Contact.Drawing
