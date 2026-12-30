/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrail

@[expose] public section

/-! # Executing counter paths in polynomial time -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {n : Ω → ℕ} {a : Ω → ℕ → A}


open SAP.Runtime.Tree

def Tree.Trail.record (s : Trail) := (s.pre,s.post,s.offset,s.tree.encode)

abbrev HasTrail (e : Ω → R) (s : Ω → Trail) := Runs e (fun x => (s x).record)

variable {s : Ω → Trail} {t d : Ω → ℕ} {q : Ω → Counter}

theorem HasTrail.tree (h : HasTrail e s) : HasTree e (fun x => (s x).tree) := h.snd.snd.snd

theorem HasTrail.down (h : HasTrail e s) : HasTrail e (fun x => (s x).down) :=
  (h.fst.append (.const [true])).pair
    ((h.tree.right.append h.snd.fst).pair (h.snd.snd.fst.pair h.tree.left))

theorem HasTrail.up (h : HasTrail e s) (ins : Bool) (k : Runs e n) :
    HasTrail e (fun x => (s x).up ins (n x)) := by
  have hm := (Runs.const true).cons
    ((Runs.const ins).test.branch h.tree.left (.const [false]))
  exact (h.fst.append hm).pair
    (h.snd.fst.pair ((h.snd.snd.fst.plus k).pair h.tree.right))

theorem HasTrail.close (h : HasTrail e s) : HasTrail e (fun x => (s x).close) :=
  h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair (.const [false])))

theorem HasTrail.advance (h : HasTrail e s) (ins : Bool) (ht : Runs e t) (k : Runs e n) :
    HasTrail e (fun x => (s x).advance ins (t x) (n x)) := by
  have ha : Runs e (fun x => (s x).offset) := h.snd.snd.fst
  have expire := (Runs.const ins).test.compl.conj
    ((ha.plus ((Runs.const 2).times k)).leN ht)
  have low := ht.ltN (ha.plus k)
  apply (h.tree.isEmpty.branch h (expire.branch h.close
    (low.branch h.down (h.up ins k)))).congr
  intro x
  by_cases z : (s x).tree = .empty
  · simp only [Trail.advance,z,ite_true]
  by_cases expire : ¬ins = true ∧ (s x).offset + 2*n x ≤ t x
  · simp only [Trail.advance,z,expire,ite_true,ite_false,Bool.false_eq_true,not_false_eq_true,and_self]
  by_cases lt : t x < (s x).offset+n x <;>
    simp only [Trail.advance,z,expire,lt,ite_true,ite_false]

theorem HasTrail.word (h : HasTrail e s) (ins : Bool) (ht : Runs e t) :
    Runs e (fun x => (s x).word ins (t x) 0) := by
  have add := h.tree.node HasTree.empty
  have trim := (h.snd.snd.fst.ltN ht).branch HasTree.empty h.tree
  apply ((h.fst.append ((Runs.const ins).test.branch add trim)).append h.snd.fst).congr
  intro x
  simp only [Trail.word,Counter.insert,Counter.trim,Trail.record]
  split_ifs <;> simp_all only [↓reduceIte]

theorem HasTree.path (h : HasTree e q) (ins : Bool) (ht : Runs e t) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ)) :
    HasTrail e (fun x => Trail.path ins (t x) (d x) (q x) (d x)) := by
  let s := fun x => Trail.path ins (t x) (d x) (q x)
  let state := fun x i => (s x i).record
  have b := h.count.bound.mul (.const (2*1+1))
  have p := ((PolyBounded.const 2).mul b).add (.const 1)
  have off := hd.bound.mul power.bound
  have bound := p.add (p.add ((((PolyBounded.const 2).mul off).add (.const 1)).add b))
  have init : Runs e (fun x => state x 0) :=
    (Runs.const []).pair ((Runs.const []).pair ((Runs.const 0).pair h))
  refine hd.iter state init ?_ bound ?_
  · let c := iterInput e d state
    have old : HasTrail c (fun u => s u.w u.i) := Runs.prev
    have m : Runs c (fun u => d u.w-(u.i+1)) :=
      hd.outer.subN (Runs.num.plus (.const 1))
    have cap : Runs c (fun u => 2^(d u.w) : Lap d → ℕ) := power.outer
    have b := Runs.twoPow m (cap.bound.mono fun _ =>
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact old.advance ins ht.outer b
  · intro x i hi
    have hw : (s x i).width ≤ (q x).encode.length := Trail.path_width _ _ _ _ _
    unfold Trail.width at hw
    have ho : (s x i).offset ≤ d x * 2^(d x) :=
      (Trail.path_offset _ _ _ _ _).trans (Nat.mul_le_mul_right _ hi)
    unfold state Trail.record
    simp only [bits_pair,bits_nat]
    have h₁ := bits_bools (s x i).pre
    have h₂ := bits_bools (s x i).post
    have h₃ := bits_bools (s x i).tree.encode
    omega

theorem HasTree.insert (h : HasTree e q) (ht : Runs e t) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ)) :
    HasTree e (fun x => Counter.insert (t x) 0 (d x) (q x)) := by
  apply ((h.path true ht hd power).word true ht).congr
  intro x
  simpa only [Nat.sub_self,ite_true] using
    Trail.path_word true (t x) (d x) (q x) (le_refl _)

theorem HasTree.trim (h : HasTree e q) (ht : Runs e t) (hd : Runs e d)
    (power : Runs e (fun x => 2^(d x) : Ω → ℕ)) :
    HasTree e (fun x => Counter.trim (t x) 0 (d x) (q x)) := by
  apply ((h.path false ht hd power).word false ht).congr
  intro x
  simpa only [Nat.sub_self,Bool.false_eq_true,ite_false] using
    Trail.path_word false (t x) (d x) (q x) (le_refl _)

end SAP.Runtime
