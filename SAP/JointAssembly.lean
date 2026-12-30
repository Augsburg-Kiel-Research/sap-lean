/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointLift

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

def grid (X : Instance ι) (ids : List ι) (B : ℚ) (m : ℕ) :=
  Explicit.grid (anchors B (ids.map X.height)) (ids.map X.height) m

def list (X : Instance ι) (ids : List ι) (B h : ℚ) (m n : ℕ) :=
  let Z := grid X ids B m
  candidates X ids Z (Contact.largeList X h ids Z n)

theorem Visible.assemble (h : Visible R U d w) (g : Outer.Geometry P y)
    (ids : List ι) (all : ∀ i, i ∈ ids) {m n : ℕ} (hd : 0 < P.d)
    (hn : P.X.capacity ≤ n * P.d)
    (hl : l ⊆ lower P y D a U) (hu : u ⊆ edge P y D (!a))
    (bl : Contact.Short (link P.X l (inward P.X y a) (anchors B (ids.map P.X.height))) m)
    (bu : Contact.Short (link P.X u (reflect P.X (inward P.X y a)) (anchors B (ids.map P.X.height))) m) :
    ∃ ans, Listed R U d w l u ans ∧ Listing P.X (large P) l u P.r (grid P.X ids B m)
      (Contact.largeList P.X P.d ids (grid P.X ids B m) n) ans := by
  obtain ⟨hl',hu'⟩ := h.ready ids all
  have ls : l ⊆ P.s := fun _ hi => sub_near P (hl'.sub (hl hi))
  have us : u ⊆ P.s := fun _ hi => sub_near P (hu'.sub (hu hi))
  have hy := inward_fits R.fits a
  obtain ⟨x,hx,xm,order⟩ := Joint.round (hy.restrict ls) (anchor_zero _ _) bl ids all
  obtain ⟨z,hz,zm,_⟩ := Joint.round ((Lower.reflect hy).restrict us) (anchor_zero _ _) bu ids all
  obtain ⟨hb,big,_⟩ := Contact.large_spec g.large
  have hd' : P.r < P.d := by linarith only [g.gap,hd]
  obtain ⟨ans,ha,lo,up⟩ := Contact.assemble hy g.room hd' hd hn ids all hb big ls us
    (fun i hi => hl'.bound i (hl hi)) (fun i hi => hu'.bound i (hu hi))
    (S := grid P.X ids B m) hx hz (fun i hi => ⟨(xm i hi).1,(xm i hi).2.1⟩)
    (fun i hi => ⟨(zm i hi).1,(zm i hi).2.1⟩)
  refine ⟨ans,⟨g,h,hl,hu,?_,?_,?_,?_⟩,ha⟩
  · intro i hi
    rw [lo i hi]
    exact (xm i hi).2.1
  · intro i hi
    rw [up i hi]
    have eq : reflect P.X (inward P.X y a) i = inward P.X y (!a) i := by
      cases a <;> simp [reflect,Tiny.inward]; ring
    rw [← eq]
    exact (zm i hi).2.1
  · intro i hi hs
    rw [lo i hi]
    exact (xm i hi).2.2 _ (anchor_base (List.mem_map.mpr ⟨_,all (R.floor i),rfl⟩))
      (R.view.lower i (h.sub (extra (hl hi) hs)))
  · intro i hi j hj
    rw [lo i hi,lo j hj]
    exact order i hi j hj

end SAP.Joint
