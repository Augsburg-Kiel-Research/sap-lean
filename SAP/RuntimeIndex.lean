/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeLarge

@[expose] public section

/-! # Locating the past and future of a vertex in a sweep order -/
namespace SAP.Runtime

private theorem index_eq {I A : Type} [DecidableEq I] [DecidableEq A]
    {a : I → A} (ha : Function.Injective a) (l : List I) (i : I) (n : ℕ) :
    (((l.map a).zipIdx n).lookup (a i)).getD (n + l.length) = n + l.idxOf i := by
  induction l generalizing n with
  | nil => simp
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp
    · simp only [List.map_cons,List.zipIdx_cons,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (ha.ne h),List.length_cons,List.idxOf_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm h),
        Bool.false_eq_true,ite_false]
      rw [show n+(l.length+1) = n+1+l.length by omega,ih]
      omega

private theorem before_index {I : Type} [DecidableEq I] (l : List I) (i : I) :
    l.take (l.idxOf i) = l.takeWhile (fun j => j != i) ∧
    l.drop (l.idxOf i) = l.dropWhile (fun j => j != i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : i = j
    · subst j; simp
    · simp [Ne.symm h,ih.1,ih.2]

variable {Ω : Type*} {R A : Type} [Code R] [Code A] [DecidableEq A]
    {I : Ω → Type} [∀ x, DecidableEq (I x)] {e : Ω → R}
    {l : ∀ x, List (I x)} {a : ∀ x, I x → A} {i : ∀ x, I x}

theorem Scan.idxOf (h : Scan e l a) (ha : ∀ x, Function.Injective (a x))
    (k : Runs e (fun x => a x (i x))) :
    Runs e (fun x => (l x).idxOf (i x)) :=
  ((h.zipIdx.lookup k).getD (Scan.count h)).congr fun x => by
    simpa only [Nat.zero_add] using index_eq (ha x) (l x) (i x) 0

theorem Scan.before (h : Scan e l a) (ha : ∀ x, Function.Injective (a x))
    (k : Runs e (fun x => a x (i x))) :
    Scan e (fun x => (l x).takeWhile (fun j => j != i x)) a :=
  (Scan.take h (h.idxOf ha k)).congr fun _ => congrArg (List.map _) (before_index _ _).1

theorem Scan.after (h : Scan e l a) (ha : ∀ x, Function.Injective (a x))
    (k : Runs e (fun x => a x (i x))) :
    Scan e (fun x => ((l x).dropWhile (fun j => j != i x)).tail) a := by
  apply (Runs.tail (Scan.drop h (h.idxOf ha k))).congr
  intro x
  simp only [(before_index (l x) (i x)).2]
  cases (l x).dropWhile (fun j => j != i x) <;> rfl

omit [DecidableEq A] in
theorem Scan.attach {I : Ω → Type} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}
    (h : Scan e l a) : Scan e (fun x => (l x).attach) (fun x i => a x i.val) :=
  h.congr fun x => by simp

end SAP.Runtime
