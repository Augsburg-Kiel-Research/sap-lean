/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeNext
public import SAP.QuantitativeTimeOrder
public import SAP.CellsSweepTable
public import SAP.CostScalars

@[expose] public section

/-! # Explicit Cartesian products, label menus and constant-size bags -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I J : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}
    {m : ∀ x, List (J x)} {b : ∀ x, J x → B}

theorem Scan.product (h : Scan e l a) (k : Scan e m b) :
    Scan e (fun x => l x ×ˢ m x) (fun x z => (a x z.1,b x z.2)) := by
  refine h.bind (fun x i => (m x).map (i,·)) _ ?_
  have h' : Scan (read l e a) (fun u => m u.w) (fun u => b u.w) := k.capture
  apply h'.mapTo
  exact (Runs.item l e a).capture.pair (Runs.item _ _ _)

theorem Runs.product {xs : Ω → List A} {ys : Ω → List B} (h : Runs e xs) (k : Runs e ys) :
    Runs e (fun x => xs x ×ˢ ys x) :=
  (h.records.product k.records).congr fun _ => List.map_id _

variable {c : ∀ x, I x ↪ A}

theorem Scan.bags [DecidableEq A] [∀ x, DecidableEq (I x)]
    (h : Scan e l (fun x => c x)) (k : ℕ) :
    Scan e (fun x => Scene.bags (l x) k) (fun x => pack (c x)) := by
  induction k with
  | zero => exact Runs.single (HasSet.empty (a := c))
  | succ k ih =>
    simp only [Scene.bags]
    refine Scan.cons (i := fun _ => ∅) ?_ HasSet.empty
    apply (h.product ih).mapTo
    let v := fun x => l x ×ˢ Scene.bags (l x) k
    let d := fun u : Cursor v => c u.w
    exact HasSet.insert (a := d) (i := fun u => u.item.1)
      (s := fun u => u.item.2) (Runs.item _ _ _).snd (Runs.item _ _ _).fst

abbrev Triple := ℚ × ℚ × ℚ
def tallKey : Tall ↪ Triple where
  toFun t := (t.main,t.band,t.v)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simp_all

def floorKey : Floor ↪ Triple where
  toFun t := (t.bottom,t.edge,t.u)
  inj' := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simp_all

abbrev TagCode := List ℕ
abbrev ReplyCode := TagCode × TagCode

def tagKey := singletonKey (Function.Embedding.refl ℕ)
def replyKey : Reply ↪ ReplyCode where
  toFun t := (tagKey t.left,tagKey t.right)
  inj' := by rintro ⟨_,_⟩ ⟨_,_⟩ h; simp_all

theorem Runs.tags {n : Ω → ℕ} (h : Runs e n) :
    Scan e (fun x => Scene.tags (n x)) (fun _ => tagKey) := by
  apply Scan.cons (i := fun _ => none) _ (Runs.const (tagKey none))
  apply h.range.records.mapTo
  exact Runs.slot.single

theorem Runs.replies {n : Ω → ℕ} (h : Runs e n) :
    Scan e (fun x => Scene.replies (n x)) (fun _ => replyKey) := by
  apply (h.tags.product h.tags).mapTo
  exact Runs.item _ _ _

theorem HasSet.triples {Ω : Type 1} {e : Ω → R} {ι : Type} {s : Ω → Finset ι}
    (a b c : ι → ℚ) (u : ℚ → ℚ → ℚ → ι) (key : ι ↪ Triple)
    (he : ∀ i, key i = (a i,b i,c i)) (hu : ∀ i j k, key (u i j k) = (i,j,k))
    (h : HasSet e (fun _ => key) s) :
    Scan e (fun x => tripleList (s x) a b c u) (fun _ => key) := by
  let f := fun _ : Ω => Function.Embedding.refl ℚ
  have v := HasSet.item (s := s) (a := fun _ => key) (e := e)
  have ha := h.image (b := f) (fun _ => a) (v.fst.congr fun x => congrArg Prod.fst (he _))
  have hb := h.image (b := f) (fun _ => b) (v.snd.fst.congr fun x => congrArg (·.2.1) (he _))
  have hc := h.image (b := f) (fun _ => c) (v.snd.snd.congr fun x => congrArg (·.2.2) (he _))
  apply ((Low.Rationals.sorted ha).product
    ((Low.Rationals.sorted hb).product (Low.Rationals.sorted hc))).records.mapTo
  exact Runs.slot.congr fun _ => (hu _ _ _).symm

end SAP.Runtime
