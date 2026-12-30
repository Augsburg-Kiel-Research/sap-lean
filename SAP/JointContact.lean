/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ContactRank
public import SAP.LayerTrim

@[expose] public section

/-! An edge for compaction is needed only if no anchor separates the
two bodies. Every intervening body supplies such an anchor. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

open Contact
variable (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (A : List ℚ)
def link (i j : ι) := i ∈ s ∧ j ∈ s ∧ X.Meet i j ∧
  (¬∃ b ∈ A, y i+X.height i ≤ b ∧ (b:ℝ) ≤ y j) ∧ y i+X.height i ≤ y j

def Anchored := ∀ i ∈ s, ∃ b ∈ A, y i ≤ (b:ℝ) ∧ (b:ℝ) ≤ y i+X.height i

def Trim (γ : ℚ) (d : ℕ) := ∃ t ⊆ s, Short (link X t y A) d ∧
  (1-γ) * X.value s ≤ X.value t

variable {X s y A} {i j : ι} {d : ℕ}
theorem higher (h : link X s y A i j) : y i < y j :=
  (lt_add_of_pos_right _ (X.height_pos i)).trans_le h.2.2.2.2

theorem simple (p : Chain (link X s y A) i d) (hi : i ∈ s) :
    ∃ l : List ι, l.length = d+1 ∧ (∀ j ∈ l, j ∈ s ∧ y j ≤ y i) ∧
      l.Pairwise (fun i j => y i > y j) ∧ (i :: l.tail).IsChain (fun j k => link X s y A k j) ∧
      i :: l.tail = l := by
  induction p with
  | start i =>
    exact ⟨[i],rfl,by simpa using hi,by simp,by simp,rfl⟩
  | @next i j k p e ih =>
    obtain ⟨l,hl,mem,ord,ch,eq⟩ := ih e.1
    have lt := higher e
    refine ⟨j::l,by simp [hl],?_,List.pairwise_cons.mpr ⟨?_,ord⟩,?_,rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨hi,le_rfl⟩
      · exact ⟨(mem _ ha).1,(mem _ ha).2.trans lt.le⟩
    · exact fun a ha => (mem a ha).2.trans_lt lt
    · change (j::l).IsChain _
      exact congrArg (List.cons j) eq ▸ List.isChain_cons_cons.mpr ⟨e,ch⟩

theorem trim [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (L : Layering (fun i j => link X s y A j i) s) :
    Trim X s y A (1/n) (depth n) := by
  obtain ⟨t,c,sub,h,loss⟩ := L.color X (show 0 < 2*n by positivity)
  refine ⟨t,sub,?_,?_⟩
  · intro i k p
    by_cases hi : i ∈ t
    · obtain ⟨l,hl,mem,ord,ch,eq⟩ := Joint.simple p hi
      have nd : l.Nodup := ord.imp (fun lt eq => (ne_of_gt lt) (congrArg y eq))
      rw [eq] at ch
      have ht := h.path (l := l) (fun i hi => (mem i hi).1) nd
        (ch.imp (fun ⦃_ _⦄ e => ⟨sub e.1,sub e.2.1,e.2.2⟩))
      exact (Nat.le_succ k).trans (hl ▸ ht.le : k+1 ≤ depth n)
    · cases p with
      | start => exact Nat.zero_le _
      | next _ e => exact (hi e.2.1).elim
  · have pos : 0 < (n : ℚ) := by positivity
    push_cast at loss
    apply le_of_mul_le_mul_left _ pos
    rw [← mul_assoc,mul_sub,mul_one,mul_one_div_cancel pos.ne']
    linarith only [loss]

end SAP.Joint
