/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMarksOutput
public import SAP.TinyPhysical

@[expose] public section

/-! A recursive layer on one palette of the two outer bands. Its input
is an interval of slots and the table for the higher groups. The only
mark choices are an input label and a split index. -/
namespace SAP.Tiny.Layer
open Cells Finset
open Quantitative.Cutoff (e η n)

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ)

abbrev Mark (ι : Type) := ι × Choice
abbrev Table (ι : Type) := ℕ → ℕ → Answer ι

def index : Fin (palette r a g).card ≃ (palette r a g) :=
  let key : Place → Lex (Bool × Lex trial.Cell) := fun p => toLex (p.1,toLex p.2)
  letI : LinearOrder Place := LinearOrder.lift' key (by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨rfl,h'⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext rfl (toLex.injective h'))
  ((palette r a g).orderIsoOfFin rfl).toEquiv

def board : Board X m (palette r a g).card where
  T := T
  grid := []
  permit := fun _ _ => false
  lo c := lo X.capacity (index r a g c).val
  width c := width (index r a g c).val

theorem geometry (hr : 2*r ≤ X.capacity) : (board T r a g).Bounds := by
  let d := index r a g
  have bound (c : Fin (palette r a g).card) := stored hr (member.mp (d c).property).2
  exact ⟨fun _ => trial.width_pos _,fun c => (bound c).1,fun c => (bound c).2.1,
    fun c b h => apart hr (member.mp (d c).property).2 (member.mp (d b).property).2
      (fun he => h (d.injective (Subtype.ext he)))⟩

def room (X : Instance ι) (i : ι) := X.capacity - X.height i

def side (X : Instance ι) (j : Mark ι) (c : Bool) :=
  if c then room X j.1 - trial.split (room X j.1) j.2 else trial.split (room X j.1) j.2

def contained (l u : ℕ) (i : ι) := l ≤ T.first i ∧ T.last i < u

instance decContained (l u : ℕ) (i : ι) : Decidable (contained T l u i) := by
  unfold contained
  infer_instance

def fits (l u : ℕ) (j : Mark ι) :=
  contained T l u j.1 ∧ 0 < room X j.1 ∧ room X j.1 ≤ r ∧
  group a (level (room X j.1)) = g ∧ trial.offered (room X j.1) j.2

instance decFits (l u : ℕ) (j : Mark ι) : Decidable (fits T r a g l u j) := by
  unfold fits
  infer_instance

def left (l : ℕ) (p : Option (Mark ι)) := p.elim l fun j => T.last j.1 + 1
def right (u : ℕ) (q : Option (Mark ι)) := q.elim u fun j => T.first j.1

def program (l u : ℕ) (H : Table ι) : Marks T (Mark ι) (palette r a g).card where
  marks := T.ids.product (List.finRange (2*trial.n+1))
  all _ := List.mem_product.mpr ⟨T.all _,List.mem_finRange _⟩
  usable j := decide (fits T r a g l u j)
  label := Prod.fst
  openAt j c := decide (trial.right (index r a g c).val.2 ≤ side X j (index r a g c).val.1)
  permit i := decide (contained T l u i ∧ r < room X i)
  gain j := X.profit j.1
  gap p q := X.value (H (left T l p) (right T u q)).tasks

variable [Fintype ι] [DecidableEq ι]

def solve (hr : 2*r ≤ X.capacity) (l u : ℕ) (H : Table ι) :=
  (program T r a g l u H).solve (board T r a g) (geometry T r a g hr) η
    (by norm_num [η,e,n]) (by norm_num [η,e,n])

theorem valid (hr : 2*r ≤ X.capacity) (l u : ℕ) (H : Table ι) :
    (program T r a g l u H).Valid (board T r a g) (solve T r a g hr l u H) :=
  ((program T r a g l u H).solve_spec (board T r a g) (geometry T r a g hr) η
    (by norm_num [η,e,n]) (by norm_num [η,e,n])).1

omit [DecidableEq ι] in
theorem convert {x : ι → palette r a g → ℚ}
    (A : Fractional X (fun d => width d.val) η x) :
    let y := fun i c => x i (index r a g c)
    Fractional X (board T r a g).width η y ∧
      fractionalValue X x = fractionalValue X y := by
  refine ⟨⟨fun c => A.positive _,fun i c => A.nonneg i _,?_,fun i c => A.small i _,
    fun c t => A.load _ t⟩,?_⟩
  · intro i
    exact ((index r a g).sum_comp (x i)).le.trans (A.unit i)
  · exact sum_congr rfl fun i _ =>
      ((index r a g).sum_comp (fun j => X.profit i * x i j)).symm

theorem compare (hr : 2*r ≤ X.capacity) (l u : ℕ) (H : Table ι)
    (js : List (Mark ι)) (ho : (program T r a g l u H).ordered js)
    {x : ι → palette r a g → ℚ} (A : Fractional X (fun d => width d.val) η x)
    (hf : ∀ i c, 0 < x i (index r a g c) → (program T r a g l u H).offered js i c) :
    let b := solve T r a g hr l u H
    let P := program T r a g l u H
    P.prize none js + (1-11*η)*fractionalValue X x ≤
      P.prize none b.marks + X.value (assigned b.cell) := by
  obtain ⟨Ay,he⟩ := convert T r a g A
  rw [he]
  exact ((program T r a g l u H).solve_spec (board T r a g) (geometry T r a g hr) η
    (by norm_num [η,e,n]) (by norm_num [η,e,n])).2 js ho _ Ay hf

end SAP.Tiny.Layer
