/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionGuard

@[expose] public section

/-! A recursive layer on one palette of the two outer bands. Its input
is an interval of slots and the table for the higher groups. The only
mark choices are an input label and a split index. -/
namespace SAP.Position.Layer
open Tiny (group level)
open Tiny.Layer (Table room contained)
open Cells Finset
open Quantitative.Cutoff (e η n)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ) (A : Plan)

abbrev Mark (ι : Type) := ι × Choice

def index : Fin (palette r a g).card ≃ (palette r a g) :=
  let key : Place → Lex (Bool × Lex grid.Cell) := fun p => toLex (p.1,toLex p.2)
  letI : LinearOrder Place := LinearOrder.lift' key (by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext rfl (toLex.injective h'))
  ((palette r a g).orderIsoOfFin rfl).toEquiv

def board : Board X m (palette r a g).card where
  T := T
  grid := []
  permit := fun _ _ => false
  lo c := A.lo X.capacity (index r a g c).val
  width c := A.width (index r a g c).val

theorem geometry (hr : 2*r ≤ X.capacity) : (board T r a g A).Bounds := by
  let d := index r a g
  have bound (c : Fin (palette r a g).card) := A.stored hr (member.mp (d c).property).2
  exact ⟨fun _ => A.width_pos _,fun c => (bound c).1,fun c => (bound c).2.1,
    fun c b h => A.disjoint hr (member.mp (d c).property).2 (member.mp (d b).property).2
      (fun he => h (d.injective (Subtype.ext he)))⟩

def side (X : Instance ι) (j : Mark ι) (c : Bool) :=
  if c then room X j.1 - grid.split (room X j.1) j.2 else grid.split (room X j.1) j.2

def fits (l u : ℕ) (j : Mark ι) :=
  contained T l u j.1 ∧ 0 < room X j.1 ∧ room X j.1 ≤ r ∧
  group a (bucket (room X j.1)) = g ∧ grid.offered (room X j.1) j.2

instance decFits (l u : ℕ) (j : Mark ι) : Decidable (fits T r a g l u j) := by
  unfold fits
  infer_instance

def left (l : ℕ) (p : Option (Mark ι)) := p.elim l fun j => T.last j.1 + 1
def right (u : ℕ) (q : Option (Mark ι)) := q.elim u fun j => T.first j.1

def program (l u : ℕ) (H : Table ι) : Marks T (Mark ι) (palette r a g).card where
  marks := T.ids.product (List.finRange (2*grid.n+1))
  all _ := List.mem_product.mpr ⟨T.all _,List.mem_finRange _⟩
  usable j := decide (fits T r a g l u j)
  label := Prod.fst
  openAt j c := decide (grid.right (index r a g c).val.2 ≤ side X j (index r a g c).val.1)
  permit i := decide (contained T l u i ∧ r < room X i)
  gain j := X.profit j.1
  gap p q := X.value (H (left T l p) (right T u q)).tasks

def ends := (List.finRange (palette r a g).card).map fun c => (index r a g c).val.2

def legal (X : Instance ι) (i : ι) (u : Span) :=
  (A.edge,u.1) ∈ palette r a g ∧ (A.edge,u.2) ∈ palette r a g ∧
  X.height i ≤ A.bend (grid.right u.2) - A.bend (grid.left u.1)

instance legalDec (X : Instance ι) (i : ι) (u : Span) :
    Decidable (legal r a g A X i u) := by unfold legal; infer_instance

def bundles (X : Instance ι) : Bundles ι Span (palette r a g).card where
  choices i := ((ends r a g).product (ends r a g)).filter fun u => decide (legal r a g A X i u)
  covers _ u c := decide (hit A u (index r a g c).val)

theorem covered (p : Place) (hp : p ∈ palette r a g) :
    ∃ c, (index r a g c).val = p :=
  ⟨(index r a g).symm ⟨p,hp⟩,congrArg Subtype.val ((index r a g).apply_symm_apply ⟨p,hp⟩)⟩

theorem choice (X : Instance ι) (i : ι) (u : Span) :
    u ∈ (bundles r a g A X).choices i ↔ legal r a g A X i u := by
  refine ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,fun h => ?_⟩
  have he (v) (hv : (A.edge,v) ∈ palette r a g) : v ∈ ends r a g := by
    obtain ⟨c,hc⟩ := covered r a g _ hv
    exact List.mem_map.mpr ⟨c,List.mem_finRange _,congrArg Prod.snd hc⟩
  exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨he _ h.1,he _ h.2.1⟩,decide_eq_true h⟩

variable [Fintype ι] [DecidableEq ι]

def solve (hr : 2*r ≤ X.capacity) (l u : ℕ) (H : Table ι) :=
  (program T r a g l u H).joint (board T r a g A) (bundles r a g A X)
    (geometry T r a g A hr) η (by norm_num [η,e,n]) (by norm_num [η,e,n])

theorem valid (hr : 2*r ≤ X.capacity) (l u : ℕ) (H : Table ι) :
    (program T r a g l u H).JointValid (board T r a g A) (bundles r a g A X)
      (solve T r a g A hr l u H) :=
  ((program T r a g l u H).joint_spec (board T r a g A) (bundles r a g A X)
    (geometry T r a g A hr) η (by norm_num [η,e,n]) (by norm_num [η,e,n])).1

omit [DecidableEq ι] in
theorem convert {x : ι → palette r a g → ℚ}
    (F : Fractional X (fun d => A.width d.val) η x) :
    let y := fun i c => x i (index r a g c)
    Fractional X (board T r a g A).width η y ∧
      fractionalValue X x = fractionalValue X y := by
  refine ⟨⟨fun c => F.positive _,fun i c => F.nonneg i _,?_,fun i c => F.small i _,
    fun c t => F.load _ t⟩,?_⟩
  · intro i
    exact ((index r a g).sum_comp (x i)).le.trans (F.unit i)
  · exact sum_congr rfl fun i _ =>
      ((index r a g).sum_comp (fun j => X.profit i * x i j)).symm

end SAP.Position.Layer
