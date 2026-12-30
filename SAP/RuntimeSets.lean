/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSet

@[expose] public section

/-! # Finite-set operations and bounded quantification -/
namespace SAP.Runtime
variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I J : Ω → Type} {e : Ω → R} {a : ∀ x, I x ↪ A} {b : ∀ x, J x ↪ B}
    {s t : ∀ x, Finset (I x)}

abbrev setRead (s : ∀ x, Finset (I x)) (e : Ω → R) (a : ∀ x, I x ↪ A) :=
  read (fun x => ordered (a x) (s x)) e (fun x => a x)

namespace HasSet

theorem item : Runs (setRead s e a) (fun u => a u.w u.item) := Runs.item _ _ _

theorem forallMem (h : HasSet e a s) (p : ∀ x, I x → Prop) [∀ x, DecidablePred (p x)]
    (hp : Runs (setRead s e a) (fun u => decide (p u.w u.item))) :
    Runs e (fun x => decide (∀ i ∈ s x, p x i)) :=
  (h.scan.forallMem p hp).congr fun _ => by simp

theorem existsMem (h : HasSet e a s) (p : ∀ x, I x → Prop) [∀ x, DecidablePred (p x)]
    (hp : Runs (setRead s e a) (fun u => decide (p u.w u.item))) :
    Runs e (fun x => decide (∃ i ∈ s x, p x i)) :=
  (h.scan.any (fun x i => decide (p x i)) hp).congr fun _ => by
    apply Bool.eq_iff_iff.mpr
    simp

theorem sum [∀ x, DecidableEq (I x)] (h : HasSet e a s) (f : ∀ x, I x → ℚ)
    (k : Runs (setRead s e a) (fun u => f u.w u.item)) :
    Runs e (fun x => ∑ i ∈ s x, f x i) := by
  apply (h.scan.map f k).sum.congr
  intro x
  have he := List.sum_toFinset (f x) (ordered_nodup (a x) (s x))
  rw [ordered_set] at he
  exact he.symm

section
variable [DecidableEq A] [∀ x, DecidableEq (I x)]

theorem insert (h : HasSet e a s) {i : ∀ x, I x} (k : Runs e (fun x => a x (i x))) :
    HasSet e a (fun x => Insert.insert (i x) (s x)) := by
  apply (Scan.toSet (a := a) (h.scan.cons (i := i) k)).congr
  intro x
  simp

theorem union (h : HasSet e a s) (k : HasSet e a t) :
    HasSet e a (fun x => s x ∪ t x) :=
  (Scan.toSet (a := a) (h.scan.append k.scan)).congr fun _ => by simp

theorem filter (h : HasSet e a s) (p : ∀ x, I x → Prop) [∀ x, DecidablePred (p x)]
    (hp : Runs (setRead s e a) (fun u => decide (p u.w u.item))) :
    HasSet e a (fun x => (s x).filter (p x)) := by
  apply (Scan.toSet (a := a) (h.scan.filter (fun x i => decide (p x i)) hp)).congr
  intro x
  apply congrArg (pack (a x))
  ext
  simp

theorem inter (h : HasSet e a s) (k : HasSet e a t) :
    HasSet e a (fun x => s x ∩ t x) := by
  apply (h.filter (fun x i => i ∈ t x) ?_).congr
  · intro x
    apply congrArg (pack (a x))
    ext
    simp
  · exact HasSet.mem (e := setRead s e a) (a := fun u => a u.w) k.capture (i := fun u => u.item) item

theorem diff (h : HasSet e a s) (k : HasSet e a t) :
    HasSet e a (fun x => s x \ t x) := by
  apply (h.filter (fun x i => i ∉ t x) ?_).congr
  · intro x
    apply congrArg (pack (a x))
    ext
    simp
  · exact (HasSet.mem (e := setRead s e a) (a := fun u => a u.w) k.capture (i := fun u => u.item) item).compl

theorem subset (h : HasSet e a s) (k : HasSet e a t) :
    Runs e (fun x => decide (s x ⊆ t x)) := by
  apply (h.forallMem (fun x i => i ∈ t x) ?_).congr
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun f _ hi => f _ hi,fun f _ hi => f hi⟩
  · exact HasSet.mem (e := setRead s e a) (a := fun u => a u.w) k.capture (i := fun u => u.item) item

end

section
variable [DecidableEq B] [∀ x, DecidableEq (J x)]

theorem image (h : HasSet e a s) (f : ∀ x, I x → J x)
    (k : Runs (setRead s e a) (fun u => b u.w (f u.w u.item))) :
    HasSet e b (fun x => (s x).image (f x)) := by
  apply (Scan.toSet (a := b) (h.scan.mapTo f (fun x => b x) k)).congr
  intro x
  apply congrArg (pack (b x))
  ext
  simp

theorem biUnion (h : HasSet e a s) (f : ∀ x, I x → Finset (J x))
    (k : HasSet (setRead s e a) (fun u => b u.w) (fun u => f u.w u.item)) :
    HasSet e b (fun x => (s x).biUnion (f x)) := by
  apply (Scan.toSet (a := b) (h.scan.bind (fun x i => ordered (b x) (f x i))
    (fun x => b x) k.scan)).congr
  intro x
  apply congrArg (pack (b x))
  ext
  simp

end
end HasSet

end SAP.Runtime
