/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeChoices
public import SAP.CostCommon

@[expose] public section

/-! Making the call stack of the local-ratio recursion explicit. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open LocalRatio Windows
attribute [local instance 2100] Finset.decidableDforallFinset

structure Frame (D : Source) where
  live : Finset (Choice D)
  pay : Choice D → ℚ
  saved : List (Choice D)
namespace Frame
variable {D : Source}

def start (s : Finset (Choice D)) : Frame D := ⟨s,fun i => D.X.profit (task i),[]⟩

def take (q : Frame D) (a : Choice D) : Frame D :=
  ⟨(family D).positive a q.pay q.live,(family D).residual a q.pay,a :: q.saved⟩

def step (q : Frame D) : Frame D :=
  if h : q.live.Nonempty then q.take ((family D).pivot q.live h) else q

def after (s : Finset (Choice D)) : ℕ → Frame D
  | 0 => start s
  | k+1 => (after s k).step

def restore (l : List (Choice D)) (t : Finset (Choice D)) : Finset (Choice D) :=
  l.foldl (fun u i => (family D).restore i u) t

theorem finish (q : Frame D) (n : ℕ) :
    restore q.step.saved ((family D).run n q.step.live q.step.pay) =
      restore q.saved ((family D).run (n+1) q.live q.pay) := by
  rw [step,Candidates.run]
  split
  · rfl
  next h =>
    have he : (family D).run n q.live q.pay = ∅ := by
      cases n with
      | zero => rfl
      | succ n => rw [Candidates.run,dite_eq_right h]
    rw [he]

theorem after_eq (s : Finset (Choice D)) (k n : ℕ) :
    restore (after s k).saved ((family D).run n (after s k).live (after s k).pay) =
      (family D).run (n+k) s (start s).pay := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [after,finish,ih]
    congr 1
    omega

theorem selected_eq (s : Finset (Choice D)) :
    selected D.X task (bottom D.X) s = restore (after s s.card).saved ∅ := by
  simpa only [Nat.zero_add,Candidates.run] using! (after_eq s s.card 0).symm

def graph (q : Frame D) := q.live.image (fun i => (i,q.pay i))
def records (D : Source) := (mark D).prodMap (Function.Embedding.refl ℚ)
def record (q : Frame D) := (pack (records D) q.graph,q.saved.map (mark D))

@[simp] theorem graph_iff {q : Frame D} {i : Choice D} {r : ℚ} :
    (i,r) ∈ q.graph ↔ i ∈ q.live ∧ q.pay i = r := by
  simp only [graph,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨j,hj,rfl,h⟩
    exact ⟨hj,h⟩
  · exact fun h => ⟨i,h.1,rfl,h.2⟩

end Frame
end Low

end SAP.Runtime
