/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CutTable

@[expose] public section

/-! Enumerate boundary lists and local guesses by bounded sequences of
insertions. The exponent is independent of the depth of the dissection. -/
namespace SAP.Dissection
open Finset
variable {α : Type} [DecidableEq α]

def subsets (xs : List α) : ℕ → List (Finset α)
  | 0 => [∅]
  | k+1 => (subsets xs k).flatMap fun f => f :: xs.map (fun x => insert x f)

theorem subsets_length (xs : List α) (k : ℕ) :
    (subsets xs k).length = (xs.length + 1)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [subsets,List.length_flatMap,List.length_cons,List.length_map,
      List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

theorem subsets_complete {s : Finset α} {xs : List α} {k : ℕ}
    (hs : ∀ i ∈ s, i ∈ xs) (hk : s.card ≤ k) : s ∈ subsets xs k := by
  induction k generalizing s with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [this,subsets]
  | succ k ih =>
    rw [subsets]
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      have hk' : (s.erase i).card ≤ k := by rw [card_erase_of_mem hi]; omega
      exact List.mem_flatMap.mpr ⟨s.erase i,ih (fun j hj => hs _ (mem_of_mem_erase hj)) hk',
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hs _ hi,insert_erase hi⟩)⟩
    · have h := not_nonempty_iff_eq_empty.mp ne
      exact List.mem_flatMap.mpr ⟨s,ih hs (by simp [h]),List.mem_cons_self⟩

structure Menu (α : Type) [DecidableEq α] where
  ids : List α
  disks : List (Disk α)
  cap : ℕ
  degree : ℕ

namespace Menu
variable (M : Menu α) (ok : α → α → Prop) [DecidableRel ok]

def lists := subsets M.ids M.cap
def parts := subsets M.disks M.degree

def states := M.disks.flatMap fun p => M.lists.map (index ok p)

def proposals : Proposals α :=
  M.disks.flatMap fun p => M.lists.flatMap fun L =>
    M.lists.flatMap fun G => M.parts.map fun ps => (index ok p L,cut ok L G ps)

theorem state_count :
    (M.states ok).length = M.disks.length * (M.ids.length+1)^M.cap := by
  simp only [states, lists, List.length_flatMap,List.length_map,
    List.map_const', List.sum_replicate_nat,subsets_length]

theorem proposal_count :
    (M.proposals ok).length = M.disks.length * ((M.ids.length+1)^M.cap *
      ((M.ids.length+1)^M.cap * (M.disks.length+1)^M.degree)) := by
  simp only [proposals, lists, parts, List.length_flatMap,List.length_map,
    List.map_const', List.sum_replicate_nat,subsets_length]

variable {M} {ok} {p : Disk α} {L G : Finset α} {ps : Finset (Disk α)}

theorem state (hp : p ∈ M.disks) (hl : L ∈ M.lists) :
    index ok p L ∈ M.states ok :=
  List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨L,hl,rfl⟩⟩

theorem proposal (hp : p ∈ M.disks) (hl : L ∈ M.lists) (hg : G ∈ M.lists)
    (hs : ps ∈ M.parts) : (index ok p L,cut ok L G ps) ∈ M.proposals ok :=
  List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨L,hl,List.mem_flatMap.mpr
    ⟨G,hg,List.mem_map.mpr ⟨ps,hs,rfl⟩⟩⟩⟩

end Menu
end SAP.Dissection
