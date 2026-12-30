/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadTicket

@[expose] public section

/-!
# Entries in the wide-window dynamic program

Each entry consists of the path, a list of reservations, and an
integer score. The numerical and placement parts of correctness
are conditional only on the interval property of the queries.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι]

structure Trial (ι σ W : Type) where
  D : Survey σ W
  X : Instance ι
  test : Test ι σ
  price : ℚ
  j : ι

structure Entry (ι W : Type) where
  x : W
  S : Stock ι
  k : ℕ

namespace Trial
variable (T : Trial ι σ W)

def unit := mesh T.X T.j
def value (e : Entry ι W) := e.k * T.unit

structure Valid (l r : ℚ) (a b : σ) (e : Entry ι W) : Prop where
  path : T.D.Path l r a b e.x
  count : e.k ≤ budget ι
  tickets : Regular T.D T.test l r a b → Booked T.D T.X T.test T.price l r a b e.x e.S
  funds : Regular T.D T.test l r a b → e.S.Funded T.X l r (T.value e)

def empty (x : W) : Entry ι W := ⟨x,⟨∅,fun _ => 0,fun _ => 0⟩,0⟩

def join (e f : Entry ι W) : Entry ι W :=
  ⟨T.D.join e.x f.x,e.S.join f.S,min (budget ι) (e.k+f.k)⟩

variable {T} {l u r : ℚ} {a b c : σ} {x : W} {e f : Entry ι W}

omit [LinearOrder ι] in
theorem empty_valid (h : T.D.Path l r a b x) (hl : l ≤ r) :
    T.Valid l r a b (empty x) := by
  refine ⟨h,Nat.zero_le _,fun _ _ hi => (notMem_empty _ hi).elim,?_⟩
  intro _ F hF
  simp only [value,empty,Stock.bill,sum_empty,Nat.cast_zero,zero_mul,add_zero]
  exact sub_nonneg.mpr (hF hl)

theorem Valid.join (he : T.Valid l u a b e) (hf : T.Valid u r b c f)
    (hl : l ≤ u) (hr : u ≤ r) : T.Valid l r a c (T.join e f) := by
  have booked (h : Regular T.D T.test l r a c) :=
    (he.tickets (h.left hf.path hr)).append (hf.tickets (h.right he.path hl))
      he.path hf.path hl hr h
  refine ⟨T.D.glue he.path hf.path,min_le_left _ _,booked,?_⟩
  intro h F hF
  have hd := (he.tickets (h.left hf.path hr)).disjoint
    (hf.tickets (h.right he.path hl)) he.path hf.path h
  have hg := (he.funds (h.left hf.path hr)).join (hf.funds (h.right he.path hl)) hd
  refine le_trans ?_ (hg F hF)
  simp only [value,Trial.join]
  rw [← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (mesh_pos _ _).le

def localJobs (T : Trial ι σ W) (Q : Cell) (a b c d : σ) : Stock ι :=
  ⟨univ.filter (fun i => T.price * T.X.height i ≤ T.X.profit i ∧
     Q.s + T.X.height i ≤ Q.t ∧ T.test i Q.s b ∧ T.test i Q.t c ∧
     ¬ T.test i Q.l a ∧ ¬ T.test i Q.r d),
   fun _ => Q.s,fun _ => Q.t⟩

variable {Q : Cell} {d : σ} {g : Entry ι W}

omit [LinearOrder ι] in
theorem local_booked (he : T.Valid Q.l Q.s a b e) (hf : T.Valid Q.s Q.t b c f)
    (hg : T.Valid Q.t Q.r c d g) :
    Booked T.D T.X T.test T.price Q.l Q.r a d (T.D.join e.x (T.D.join f.x g.x))
      (T.localJobs Q a b c d) := by
  intro i hi
  obtain ⟨hp,hfit,h₁,h₂,h₃,h₄⟩ := (mem_filter.mp hi).2
  have hh := T.D.glue hf.path hg.path
  refine ⟨hp,hfit,Q.ls.le,Q.tr.le,?_,?_,h₃,h₄⟩
  · change T.D.passes _ _ _ _ i Q.s
    rw [Survey.passes,T.D.left he.path hh le_rfl,(T.D.last he.path).2]
    exact h₁
  · change T.D.passes _ _ _ _ i Q.t
    rw [Survey.passes,T.D.right he.path hh Q.st.le,T.D.left hf.path hg.path le_rfl,
      (T.D.last hf.path).2]
    exact h₂

end Trial
end SAP.Quantitative.Trim.Broad
