/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineGroup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

@[expose] public section

/-!
# Bounded depth-first traversals on encoded records

For a polynomial number of iterations the entire frontier is of polynomial
encoded length provided every reachable subproblem has polynomial size.
The branching factor need not be constant. The number of iterations is an
explicit unary counter computed from the root record.
-/

namespace DSA.Machine.Boxing.Stack
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {A : α ↪ Tape} {B : β ↪ Tape}

def step (next : α → List α) (work : α → β) (root : α)
    (s : List α × List β) (_ : Bool) :=
  if s.1.isEmpty then s else
    let v := s.1.headD root
    (next v ++ s.1.tail,s.2 ++ [work v])

def run (next : α → List α) (work : α → β) (root : α) (n : ℕ) (s : List α × List β) :=
  (List.replicate n false).foldl (step next work root) s

def visit (next : α → List α) (work : α → β) (count : α → ℕ) (root : α) :=
  (run next work root (count root) ([root],[])).2

variable {next : α → List α} {work : α → β} {count : α → ℕ}

theorem run_add (root : α) (m n : ℕ) (s : List α × List β) :
    run next work root (m+n) s = run next work root n (run next work root m s) := by
  rw [run,List.replicate_add,List.foldl_append]
  rfl

theorem run_cons (root v : α) (n : ℕ) (vs : List α) (ys : List β) :
    run next work root (n+1) (v::vs,ys) =
      run next work root n (next v ++ vs,ys ++ [work v]) := by
  rw [run,List.replicate_succ,List.foldl_cons]
  rfl

theorem run_empty (root : α) (n : ℕ) (ys : List β) :
    run next work root n ([],ys) = ([],ys) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,List.replicate_succ,List.foldl_cons]
    exact ih

def stateCode (A : α ↪ Tape) (B : β ↪ Tape) := encProd (encList A) (encList B)

theorem step_time (hn : ComputableInPolyTime next A (encList A))
    (hw : ComputableInPolyTime work A B) :
    ComputableInPolyTime
      (fun p : (α × List α × List β) × Bool => step next work p.1.1 p.1.2 p.2)
      (encProd (encProd A (stateCode A B)) encBool) (stateCode A B) := by
  have hs := fst (encProd A (stateCode A B)) encBool
  have hv := listHeadDWithInput hs.snd'.fst' hs.fst'
  apply ((listIsEmpty (encA := A)).comp hs.snd'.fst').ite hs.snd'
  exact ((listAppend A).comp ((hn.comp hv).prod ((listTail A).comp hs.snd'.fst'))).prod
    ((listAppend B).comp (hs.snd'.snd'.prod ((cons B).comp ((hw.comp hv).prod (const [])))))

def bits (A : α ↪ Tape) (x : α) := (A x).length

theorem image_bound {f : α → β} (hf : ComputableInPolyTime f A B)
    {R : α → α → Prop} {u : α → ℕ} (hu : PolyBounded (bits A) u)
    (hs : ∀ x y, R x y → bits A y ≤ u x) :
    ∃ b, PolyBounded (bits A) b ∧ ∀ x y, R x y → bits B (f y) ≤ b x := by
  obtain ⟨p,hp,h⟩ := hf.polyBounded_length
  obtain ⟨c,d,hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  refine ⟨_,(PolyBounded.const c).mul ((hu.add (PolyBounded.const 1)).pow d),?_⟩
  intro x y he
  exact (h y).trans ((hcd _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (hs x y he)) _)))

theorem visit_time (hn : ComputableInPolyTime next A (encList A))
    (hw : ComputableInPolyTime work A B) (hc : ComputableInPolyTime count A encUnary)
    (R : α → α → Prop) (hr : ∀ x, R x x)
    (hnext : ∀ x v, R x v → ∀ w ∈ next v, R x w)
    {u : α → ℕ} (hu : PolyBounded (bits A) u)
    (hs : ∀ x y, R x y → bits A y ≤ u x) :
    ComputableInPolyTime (visit next work count) A (encList B) := by
  obtain ⟨b,hb,hb'⟩ := image_bound hw hu hs
  obtain ⟨k,hk,hk'⟩ := image_bound hn hu hs
  have ct : PolyBounded (bits A) count := hc.polyBounded_length.mono fun x =>
    by simp [encUnary_apply]
  have size := (((PolyBounded.const 2).mul (((ct.mul hk).add (PolyBounded.const 1)).mul
    (((PolyBounded.const 2).mul hu).add (PolyBounded.const 1)))).add (PolyBounded.const 1)).add
    (ct.mul (((PolyBounded.const 2).mul hb).add (PolyBounded.const 1)))
  let inv := fun (x : α) (done : List Bool) (s : List α × List β) =>
    s.1.length ≤ done.length * k x + 1 ∧ (∀ v ∈ s.1, R x v) ∧
    s.2.length ≤ done.length ∧ ∀ y ∈ s.2, bits B y ≤ b x
  have h₀ : ComputableInPolyTime (fun x : α => ([x],([] : List β))) A (stateCode A B) :=
    ((cons A).comp (id'.prod (const []))).prod (const [])
  have hrun : ComputableInPolyTime
      (fun x => run next work x (count x) ([x],[])) A (stateCode A B) := by
    refine (foldlWith_spec (step := step next work) id' (replicate hc (const (encOut := encBool) false)) h₀
      (step_time hn hw) inv ?_ ?_ size ?_).1
    · intro x
      simp [inv,hr]
    · intro x done s value _ h
      obtain ⟨hl,hr',hl',hy⟩ := h
      let v := s.1.headD x
      have hv : R x v := by
        rcases s with ⟨_|⟨a,l⟩,ys⟩
        · exact hr x
        · exact hr' a (List.mem_cons_self ..)
      have hd : (next v).length ≤ k x :=
        (Cslib.Encoding.length_le_length_encList _ _).trans (hk' x v hv)
      rw [step]
      split
      · unfold inv
        simp only [List.length_append,List.length_singleton,Nat.succ_mul]
        exact ⟨by omega,hr',by omega,hy⟩
      change inv x _ (next v ++ s.1.tail,s.2 ++ [work v])
      unfold inv
      simp only [List.length_append,List.length_tail,List.length_singleton,
        List.mem_append,List.mem_singleton,Nat.succ_mul]
      refine ⟨by omega,?_,by omega,?_⟩
      · rintro w (h|h)
        · exact hnext x v hv w h
        · exact hr' w (List.mem_of_mem_tail h)
      · rintro y (h|rfl)
        · exact hy y h
        · exact hb' _ _ hv
    · intro x done s hp h
      have hh : done.length ≤ count x := by simpa using hp.length_le
      rw [stateCode,length_encProd]
      apply Nat.add_le_add
      · apply Nat.add_le_add_right
        apply Nat.mul_le_mul_left
        exact length_encList_le_mul A (h.1.trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _)) (fun v hv => hs x v (h.2.1 v hv))
      · exact length_encList_le_mul B (h.2.2.1.trans hh) h.2.2.2
  exact hrun.snd'

theorem sublist_size {xs ys : List α} (A : α ↪ Tape) (h : xs.Sublist ys) :
    bits (encList A) xs ≤ bits (encList A) ys := by
  rw [bits,bits,length_encList,length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

end DSA.Machine.Boxing.Stack
