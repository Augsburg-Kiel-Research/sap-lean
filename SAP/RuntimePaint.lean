/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeOuter
public import SAP.RuntimeScale
public import SAP.RuntimeIndex
public import SAP.JointProgram

@[expose] public section

/-! # Computing the pairwise coloring family for the joint comparison -/
namespace SAP.Runtime
open Joint.Color Turing.MultiTapeTM

def paint (n : ℕ) (f : Paint) := (List.range (n+1)).map f

variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {n i : Ω → ℕ} {f : Ω → Paint}

abbrev HasPaint (e : Ω → R) (n : Ω → ℕ) (f : Ω → Paint) :=
  Runs e (fun x => paint (n x) (f x))

theorem HasPaint.apply (h : HasPaint e n f) (hi : Runs e i) (hk : ∀ x, i x ≤ n x) :
    Runs e (fun x => f x (i x)) :=
  ((h.atIndex hi).getD (.const false)).congr fun x => by
    have := Nat.lt_succ_of_le (hk x)
    simp [paint,this]

theorem HasPaint.rise (h : HasPaint e n f) (hn : Runs e n) (b : Bool) :
    HasPaint e n (fun x => rise b (f x)) := by
  let c := read (fun x => List.range (n x + 1)) e (fun _ i => i)
  have hc : HasPaint c (fun u => n u.w) (fun u => f u.w) := h.capture
  have hi : Runs c (fun u => u.item) := Runs.slot
  have a := hc.apply (hi.divN (.const 2))
    (fun u => (Nat.div_le_self _ _).trans (Nat.le_of_lt_succ (List.mem_range.mp u.mem)))
  have bit : Runs c (fun u => b ^^ f u.w (u.item/2)) := by
    cases b
    · exact a.congr fun _ => by simp
    · exact a.negBool.congr fun _ => by simp
  apply Runs.select (hn.plus (.const 1)).range
  exact ((hi.modN (.const 2)).equal (.const 0)).branch a bit

theorem HasPaint.swap (h : HasPaint e n f) :
    HasPaint e n (fun x => swap (f x)) :=
  (h.select (fun _ => Bool.not) Runs.slot.negBool).congr
    fun _ => by rw [paint,paint,List.map_map]; rfl

theorem Runs.had (h : Runs e n) :
    Scan e (fun x => had (Nat.log 2 (n x)+1)) (fun x => paint (n x)) := by
  let len := fun x => Nat.log 2 (n x)+1
  let state := fun x j => (Joint.Color.had j).map (paint (n x))
  have hl : Runs e len := (h.log₂.congr (f' := fun x => Nat.log 2 (n x))
    (fun _ => Nat.log2_eq_log_two)).plus (.const 1)
  have initial : Runs e (fun x => state x 0) :=
    ((h.plus (.const 1)).range.select (fun _ _ => false) (.const false)).single
  have width := ((PolyBounded.const 4).mul (h.bound.add (.const 1)))
  have b := (h.bound.add (.const 1)).mul (.const (2*1+1))
  have size := width.mul (((PolyBounded.const 2).mul b).add (.const 1))
  refine hl.iter state initial ?_ size ?_
  · let c := iterInput e len state
    let l := fun u : Lap len => Joint.Color.had u.i
    let d := read l c (fun u => paint (n u.w))
    have old : Scan c l (fun u => paint (n u.w)) := Runs.prev
    have item : HasPaint d (fun u => n u.w.w) (fun u => u.item) := Runs.item _ _ _
    have step (b : Bool) : Scan c (fun u => (l u).map (rise b)) (fun u => paint (n u.w)) :=
      Scan.mapTo old _ _ (item.rise h.outer.capture b)
    exact Scan.append (step false) (step true)
  · intro x j hj
    apply bits_map
    · rw [Joint.Color.size]
      have ht := (family_size (n x)).2
      simp only [family,List.length_append,List.length_map,Joint.Color.size] at ht
      exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj).trans (by unfold len; omega)
    · intro u _
      exact (bits_bools _).trans (by simp [paint])

theorem Runs.family (h : Runs e n) :
    Scan e (fun x => family (n x)) (fun x => paint (n x)) := by
  let c := read (fun x => Joint.Color.had (Nat.log 2 (n x)+1)) e (fun x => paint (n x))
  have item : HasPaint c (fun u => n u.w) (fun u => u.item) := Runs.item _ _ _
  apply Scan.append h.had
  apply Scan.mapTo h.had
  exact item.swap

end SAP.Runtime
