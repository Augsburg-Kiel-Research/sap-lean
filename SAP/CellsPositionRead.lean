/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionWindow

@[expose] public section

/-! Translate selected bundles into actual addresses and merge the
two types of assignments in the current group. -/
namespace SAP.Position.Layer
open Cells Finset
open Tiny.Layer (Table room contained)

variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {r : ℚ} {a : ℕ} {g : ℤ} {A : Plan} {l u : ℕ} {H : Table ι}

abbrev Output (ι : Type) (r : ℚ) (a : ℕ) (g : ℤ) :=
  Bundles.Result ι Span (Mark ι) (palette r a g).card

def addr (A : Plan) (X : Instance ι) (b : Output ι r a g) (i : ι) : ℚ :=
  match b.bundle i with
  | none => b.addr i
  | some v => if A.edge then X.capacity-A.bend (grid.right v.2) else A.bend (grid.left v.1)

variable {b : Output ι r a g} [DecidableEq ι] [Fintype ι]

abbrev OK (T : Schedule X m) (A : Plan) (l u : ℕ) (H : Table ι) (b : Output ι r a g) :=
  (program T r a g l u H).JointValid (board T r a g A) (bundles r a g A X) b

variable (h : OK T A l u H b) {i j : ι} {v w : Span} {c : Fin (palette r a g).card}

omit [DecidableEq ι] in
include h in
theorem bundle_ticket (hi : b.bundle i = some v) :
    Ticket T r a g A l u H b.route i (addr A X b i) A.edge v := by
  obtain ⟨hl,hu,hh⟩ := (choice r a g A X i v).mp (h.exactFit.menu i _ hi)
  obtain ⟨c,hc⟩ := covered r a g _ hu
  have he := A.mono.lt_iff_lt.mp (sub_pos.mp ((X.pos i).trans_le hh))
  refine ⟨⟨hl,hu,?_,?_⟩,c,hc,h.exactFit.allow i c ?_⟩
  · rw [coord,addr,hi]
    cases h : A.edge <;> simp; linarith
  · rw [coord,addr,hi]
    cases h : A.edge <;> simp; linarith
  · rw [Bundles.takes,hi]
    change decide (hit A v (index r a g c).val) = true
    rw [hc]
    exact decide_eq_true ⟨rfl,he,Ramp.ordered _⟩

omit [DecidableEq ι] in
include h in
theorem cell_ticket (hi : b.cell i = some c) :
    let p := (index r a g c).val
    Ticket T r a g A l u H b.route i (addr A X b i) p.1 (p.2,p.2) := by
  obtain ⟨hp,he,_⟩ := h.permission _ _ hi
  let p := (index r a g c).val
  have hb : A.lo X.capacity p ≤ b.addr i ∧ b.addr i + X.height i ≤ A.hi X.capacity p :=
    h.bounds _ _ hi
  refine ⟨⟨(index r a g c).property,(index r a g c).property,?_,?_⟩,c,rfl,hp⟩ <;>
    rw [addr,he] <;> simp only [coord] <;>
    rcases A.endpoints X.capacity p with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    rw [h₁] <;> simp <;> linarith

omit [DecidableEq ι] in
include h in
theorem bundle_sep (hr : 2*r ≤ X.capacity) (hne : i ≠ j) (hm : X.Meet i j)
    (hi : b.bundle i = some v) (hj : b.bundle j = some w) :
    addr A X b i + X.height i ≤ addr A X b j ∨ addr A X b j + X.height j ≤ addr A X b i := by
  have hv := (bundle_ticket h hi).1
  have hw := (bundle_ticket h hj).1
  apply hv.separate hw hr
  intro _
  by_contra! hno
  have no (c) (ht : hit A v (index r a g c).val) (ht' : hit A w (index r a g c).val) : False := by
    apply h.exactFit.distinct i j hne hm c
    · rw [Bundles.takes,hi]
      exact decide_eq_true ht
    · rw [Bundles.takes,hj]
      exact decide_eq_true ht'
  rcases le_total (grid.left v.1) (grid.left w.1) with ht|ht
  · obtain ⟨c,hc⟩ := covered r a g _ hw.first
    apply no c <;> rw [hc]
    · exact ⟨rfl,ht.trans_lt (Ramp.ordered _),hno.1⟩
    · exact ⟨rfl,Ramp.ordered _,A.mono.lt_iff_lt.mp
        (by linarith only [hw.lower,hw.upper,X.pos j])⟩
  · obtain ⟨c,hc⟩ := covered r a g _ hv.first
    apply no c <;> rw [hc]
    · exact ⟨rfl,Ramp.ordered _,A.mono.lt_iff_lt.mp
        (by linarith only [hv.lower,hv.upper,X.pos i])⟩
    · exact ⟨rfl,ht.trans_lt (Ramp.ordered _),hno.2⟩

omit [DecidableEq ι] in
include h in
theorem mixed_sep (hr : 2*r ≤ X.capacity) (hm : X.Meet i j)
    (hi : b.cell i = some c) (hj : b.bundle j = some v) :
    addr A X b i + X.height i ≤ addr A X b j ∨ addr A X b j + X.height j ≤ addr A X b i := by
  apply (cell_ticket h hi).1.separate (bundle_ticket h hj).1 hr
  intro he
  by_contra! hno
  apply (h.permission i c hi).2.2 j _ hm
  rw [Bundles.takes,hj]
  exact decide_eq_true ⟨he,hno.1,hno.2⟩

end SAP.Position.Layer
