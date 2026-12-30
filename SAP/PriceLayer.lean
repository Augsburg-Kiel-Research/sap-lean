/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PricePath
public import SAP.PriceAssign

@[expose] public section

/-! A palette for one window. The actual solver enumerates spans on
both edges, regardless of which edge was used in the comparison. -/
namespace SAP.Quantitative.Price.Layer
open Finset Cells
open Position.Layer (Mark left right side)
open Tiny.Layer (Table room contained)
open Cutoff (e η n)
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r p : ℚ) (t : ℕ)
def size := 2*count t
def index : Fin (size t) ≃ Place t :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _))

def lo (C : ℚ) (u : Place t) := if u.1 then C-stop p u.2 else start p u.2
def board : Board X m (size t) where
  T := T
  grid := []
  permit := fun _ _ => false
  lo c := lo p t X.capacity (index t c)
  width _ := width t p

variable {p t}
theorem safe (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) (u : Place t) :
    0 ≤ lo p t X.capacity u ∧ lo p t X.capacity u + width t p ≤ X.capacity := by
  have hl := (mul_pos mp hp).le.trans (interval hp u.2).1
  have hh := (interval hp u.2).2
  have hm := X.cap_pos
  unfold lo
  unfold stop at *
  split <;> constructor <;> linarith

theorem apart (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) {u v : Place t} (h : u ≠ v) :
    lo p t X.capacity u + width t p ≤ lo p t X.capacity v ∨
      lo p t X.capacity v + width t p ≤ lo p t X.capacity u := by
  obtain ⟨a,i⟩ := u
  obtain ⟨d,j⟩ := v
  by_cases he : a = d
  · subst d
    rcases separate hp (show i ≠ j from fun e => h (Prod.ext rfl e)) with hi|hi <;>
      cases a <;> simp only [lo,stop,ite_true,Bool.false_eq_true,ite_false] at * <;>
      first | left; linarith | right; linarith
  · have hl := (interval hp i).2
    have hh := (interval hp j).2
    cases a <;> cases d <;> simp only [lo,stop,ite_true,Bool.false_eq_true,ite_false] at * <;>
      first | contradiction | left; linarith | right; linarith

theorem geometry (t : ℕ) (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity) : (board T p t).Bounds :=
  ⟨fun _ => wd _ hp,fun _ => (safe hp hr _).1,fun _ => (safe hp hr _).2,
    fun _ _ h => apart hp hr ((index t).injective.ne h)⟩

variable (p t)
def fits (l u : ℕ) (j : Mark ι) :=
  contained T l u j.1 ∧ room X j.1 ≤ r ∧ ∀ d, margin*p ≤ side X j d

instance decFits (l u : ℕ) (j : Mark ι) : Decidable (fits T r p l u j) := by
  unfold fits
  infer_instance

def program (l u : ℕ) (H : Table ι) : Marks T (Mark ι) (size t) where
  marks := T.ids.product (List.finRange (2*Position.grid.n+1))
  all _ := List.mem_product.mpr ⟨T.all _,List.mem_finRange _⟩
  usable j := decide (fits T r p l u j)
  label := Prod.fst
  openAt j c := decide (stop p (index t c).2 ≤ side X j (index t c).1)
  permit i := decide (contained T l u i ∧ r < room X i)
  gain j := X.profit j.1
  gap h k := X.value (H (left T l h) (right T u k)).tasks

def bundles (X : Instance ι) : Bundles ι (Bundle t) (size t) where
  choices i := (([false,true] : List Bool) ×ˢ (List.finRange (count t) ×ˢ
    List.finRange (count t))).filter fun u => decide (X.height i ≤ stop p u.2.2 - start p u.2.1)
  covers _ u c := decide (uses p u (index t c))

theorem choice (X : Instance ι) (i : ι) (u : Bundle t) :
    u ∈ (bundles p t X).choices i ↔ X.height i ≤ stop p u.2.2 - start p u.2.1 := by
  obtain ⟨d,l,h⟩ := u
  cases d <;> simp [bundles,List.mem_product]

variable [Fintype ι] [DecidableEq ι] (hp : 0 < p) (hr : 2*(4*K*p) ≤ X.capacity)
include hp hr
def solve (l u : ℕ) (H : Table ι) :=
  (program T r p t l u H).joint (board T p t) (bundles p t X)
    (geometry T t hp hr) η (by norm_num [η,e,n]) (by norm_num [η,e,n])

theorem valid (l u : ℕ) (H : Table ι) :
    (program T r p t l u H).JointValid (board T p t) (bundles p t X)
      (solve T r p t hp hr l u H) :=
  ((program T r p t l u H).joint_spec (board T p t) (bundles p t X)
    (geometry T t hp hr) η (by norm_num [η,e,n]) (by norm_num [η,e,n])).1

end SAP.Quantitative.Price.Layer
