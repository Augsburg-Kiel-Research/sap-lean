/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyBenchmark

@[expose] public section

/-! Translate cells on both sides back to physical addresses. -/
namespace SAP.Tiny
open Quantitative.Cutoff

def lo (C : ℚ) (p : Place) :=
  if p.1 then C - trial.right p.2 else trial.left p.2

def Apart (C : ℚ) (p q : Place) :=
  lo C p + width p ≤ lo C q ∨ lo C q + width q ≤ lo C p

variable {C r : ℚ} {p q : Place} {a : ℕ} {g g' : ℤ}

theorem left_nonneg (c : trial.Cell) : 0 ≤ trial.left c :=
  (mul_nonneg (by linarith [trial.small]) (positive c.1).le).trans (trial.band c).1

theorem endpoints (p : Place) :
    (p.1 = false ∧ lo C p = trial.left p.2 ∧ lo C p + width p = trial.right p.2) ∨
    (p.1 = true ∧ lo C p = C - trial.right p.2 ∧ lo C p + width p = C - trial.left p.2) := by
  rcases p with ⟨a,c⟩
  cases a
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,by simp [lo,width,Grid.right]; ring⟩

theorem stored (hr : 2*r ≤ C) (hp : trial.right p.2 ≤ r) :
    0 ≤ lo C p ∧ lo C p + width p ≤ C ∧
      (lo C p + width p ≤ r ∨ C-r ≤ lo C p) := by
  have hn := left_nonneg p.2
  have hw : 0 < width p := trial.width_pos _
  rcases endpoints (C := C) p with ⟨_,h,h'⟩ | ⟨_,h,h'⟩
  · exact ⟨h.symm ▸ hn,by linarith,.inl (h'.trans_le hp)⟩
  · exact ⟨by linarith,by linarith,.inr (by linarith)⟩

theorem apart (hr : 2*r ≤ C) (hp : trial.right p.2 ≤ r) (hq : trial.right q.2 ≤ r)
    (ne : p ≠ q) : Apart C p q := by
  have hs (h : p.1 = q.1) := trial.apart p.2 q.2 (fun e => ne (Prod.ext h e))
  unfold Apart
  rcases endpoints (C := C) p with ⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases endpoints (C := C) q with ⟨x,y,z⟩|⟨x,y,z⟩
  · rw [c,z,y,b]
    exact hs (a.trans x.symm)
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · rcases hs (a.trans x.symm) with h|h
    · exact .inr (by linarith)
    · exact .inl (by linarith)

theorem across_groups (hr : 2*r ≤ C) (h : g < g') (hp : p ∈ palette r a g)
    (hq : q ∈ palette r a g') : Apart C p q := by
  apply apart hr (member.mp hp).2 (member.mp hq).2
  rintro rfl
  have h' := disjoint h hp hq
  unfold Grid.right at h'
  linarith [trial.width_pos p.2.1]

variable {ι : Type} {P : Classes ι} {z : ι → Choice} {j : ι}

theorem protects (h : trial.right p.2 ≤ roomOn P z p.1 j) :
    lo P.X.capacity p + width p ≤ trial.split (P.residual j) (z j) ∨
    trial.split (P.residual j) (z j) + P.X.height j ≤ lo P.X.capacity p := by
  rcases endpoints (C := P.X.capacity) p with ⟨e,_,h'⟩|⟨e,h',_⟩
  · rw [e] at h
    exact .inl (h'.trans_le h)
  · rw [e,roomOn,ite_eq_left rfl] at h
    unfold Classes.residual at h ⊢
    right; linarith

end SAP.Tiny
