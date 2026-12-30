/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeIteration

@[expose] public section

/-! # Parsing counter trees by dynamic programming on suffixes -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {n : Ω → ℕ} {a : Ω → ℕ → A}


abbrev Word := List Bool

def parsed (n : ℕ) (w : Word) : Word × Word :=
  ((Counter.parse n w).1.encode,(Counter.parse n w).2)

def parses (n : ℕ) (w : Word) :=
  (List.range (w.length+1)).map fun j => parsed n (w.drop j)

private theorem parsed_suffix (n : ℕ) (w : Word) : (parsed n w).2 <:+ w := by
  unfold parsed
  dsimp only
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact List.suffix_refl _
    | cons b w => cases b <;> exact ⟨[_],rfl⟩
  | succ n ih =>
    cases w with
    | nil => exact List.suffix_refl _
    | cons b w =>
      have ht : w <:+ b::w := ⟨[b],rfl⟩
      cases b
      · exact ht
      · exact (ih (Counter.parse n w).2).trans ((ih w).trans ht)

private theorem parsed_lookup (n : ℕ) (w u : Word) (h : u <:+ w) :
    ((parses n w)[w.length-u.length]?).getD ([],[]) = parsed n u := by
  obtain ⟨v,rfl⟩ := h
  have he : v.length < v.length + u.length + 1 := by omega
  simp [parses,List.length_append,he]

private theorem parsed_succ (n : ℕ) (w : Word) :
    parsed (n+1) w =
      if w.headD false then
        let l := parsed n w.tail
        let r := parsed n l.2
        (true::(l.1++r.1),r.2)
      else ([false],w.tail) := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

variable {w u : Ω → Word}

theorem Runs.parseGet (h : Runs e (fun x => parses (n x) (w x)))
    (hw : Runs e w) (hu : Runs e u) (hs : ∀ x, u x <:+ w x) :
    Runs e (fun x => parsed (n x) (u x)) :=
  ((h.atIndex (hw.count.subN hu.count)).getD (.const ([],[]))).congr
    fun x => parsed_lookup _ _ _ (hs x)

theorem Runs.parseStep (h : Runs e (fun x => parses (n x) (w x)))
    (hw : Runs e w) (hu : Runs e u) (hs : ∀ x, u x <:+ w x) :
    Runs e (fun x => parsed (n x+1) (u x)) := by
  have ht (x : Ω) : (u x).tail <:+ w x := by
    refine List.IsSuffix.trans ?_ (hs x)
    cases u x with
    | nil => exact List.suffix_refl _
    | cons b w => exact ⟨[b],rfl⟩
  have hl := Runs.parseGet h hw hu.tail ht
  have hr := Runs.parseGet h hw hl.snd (fun x => (parsed_suffix _ _).trans (ht x))
  have yes := ((Runs.const true).cons (hl.fst.append hr.fst)).pair hr.snd
  exact ((hu.headD (.const false)).test.branch yes
    ((Runs.const [false]).pair hu.tail)).congr fun _ => (parsed_succ _ _).symm

private theorem parse_zero (w : Word) : parsed 0 w = ([false],w.tail) := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem Runs.parses (h : Runs e n) (hw : Runs e w) :
    Runs e (fun x => Runtime.parses (n x) (w x)) := by
  have b := hw.count.bound
  have r := b.mul (.const (2*1+1))
  have p := (((PolyBounded.const 2).mul b).add (.const 1)).mul (.const (2*1+1))
  have pair := (((PolyBounded.const 2).mul p).add (.const 1)).add r
  have size := (b.add (.const 1)).mul (((PolyBounded.const 2).mul pair).add (.const 1))
  let state := fun x j => Runtime.parses j (w x)
  have ix := (hw.count.plus (.const 1)).range
  refine h.iter state ?_ ?_ size ?_
  · apply ix.select
    exact ((Runs.const [false]).pair (hw.capture.drop Runs.slot).tail).congr
      fun _ => (parse_zero _).symm
  · let c := iterInput e n state
    let d := read (fun u => List.range ((w u.w).length+1)) c (fun _ i => i)
    have ht : Runs c (fun t => Runtime.parses t.i (w t.w)) := Runs.prev
    have old : Runs d (fun u => Runtime.parses u.w.i (w u.w.w)) := ht.capture
    have inp : Runs d (fun u => w u.w.w) := hw.outer.capture
    apply Runs.select ix.outer
    exact Runs.parseStep old inp (inp.drop Runs.slot) (fun _ => List.drop_suffix _ _)
  · intro x j _
    apply bits_map (by simp)
    intro k _
    have hs := Counter.parse_size j ((w x).drop k)
    rw [List.length_drop] at hs
    unfold parsed
    rw [bits_pair]
    apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 _) _)
    · apply (bits_bools _).trans
      apply Nat.mul_le_mul_right
      omega
    · apply (bits_bools _).trans
      apply Nat.mul_le_mul_right
      rw [Counter.length_encode]
      omega

theorem Runs.parsed (h : Runs e n) (hw : Runs e w) :
    Runs e (fun x => Runtime.parsed (n x) (w x)) :=
  Runs.parseGet (h.parses hw) hw hw (fun _ => List.suffix_refl _)

end SAP.Runtime
