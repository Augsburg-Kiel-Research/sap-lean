/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTokenization

@[expose] public section

/-!
# A fixed comparison through the endpoint sweep

The token test is performed after every arrival. For a prescribed
assignment, a bound at all task starts suffices for the sweep to finish.
The list is in reverse processing order, with arbitrary ties.
-/

namespace SAP.Cells
open Finset Trace

structure Schedule {ι : Type} (I : Instance ι) (m : ℕ) where
  first : ι → ℕ
  last : ι → ℕ
  length : ∀ i, first i ≤ last i
  ends : ∀ i, last i < m
  starts : ∀ i j, (first i ≤ first j ∧ first j ≤ last i) ↔ I.Active i (I.start j)
  ids : List ι
  nodup : ids.Nodup
  all : ∀ i, i ∈ ids
  sorted : ids.Pairwise (fun i j => first j ≤ first i)

namespace Schedule
variable {ι κ : Type} {I : Instance ι} {m : ℕ} (T : Schedule I m)
    (f : ι → Option κ) (zs : ι → ℚ) (bits : ι → Bool)

def action (i : ι) (c : κ) : Arrival κ :=
  ⟨T.first i,T.last i,c,Coin.tokens (zs i) (bits i)⟩

def trace : List ι → List (Arrival κ)
  | [] => []
  | i::xs => match f i with
    | none => trace xs
    | some c => action T zs bits i c :: trace xs

theorem starts_before (xs : List ι) (t : ℕ) (h : ∀ i ∈ xs, T.first i ≤ t) :
    atMost t (T.trace f zs bits xs) := by
  induction xs with
  | nil => simp [trace,atMost]
  | cons i xs ih =>
    have hh := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [trace]
    cases f i with
    | none => exact hh
    | some c =>
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact h i List.mem_cons_self
      · exact hh e he

theorem ordered (xs : List ι) (h : xs.Pairwise (fun i j => T.first j ≤ T.first i)) :
    Ordered m (T.trace f zs bits xs) := by
  induction xs with
  | nil => exact Ordered.nil
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    rw [trace]
    cases f i with
    | none => exact ih hb
    | some c =>
      exact Ordered.cons (a := T.action zs bits i c) (ih hb) (T.starts_before f zs bits xs _ ha)
        (T.length i) (T.ends i)

variable [DecidableEq ι] [DecidableEq κ]

theorem live_eq (xs : List ι) (h : xs.Nodup) (c : κ) (j : ι) :
    live c (T.first j) (T.trace f zs bits xs) =
      ∑ i ∈ xs.toFinset, if f i = some c ∧ I.Active i (I.start j)
        then Coin.tokens (zs i) (bits i) else 0 := by
  induction xs with
  | nil => simp [trace,live]
  | cons i xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using ha),trace]
    cases hv : f i with
    | none => simpa [hv] using ih hb
    | some d =>
      rw [live,ih hb,add_comm]
      simp [action,T.starts,eq_comm]

variable [Fintype ι]

theorem token_count (c : κ) (j : ι) :
    live c (T.first j) (T.trace f zs bits T.ids) =
      Coin.count (tests I f (c,j)) zs bits := by
  rw [live_eq T f zs bits T.ids T.nodup,show T.ids.toFinset = univ by ext; simp [T.all]]
  rw [Coin.count,tests,requests,sum_filter]

theorem accepted {η L : ℚ} {d : ℕ} (hm : m ≤ 2^d) (hd : (d:ℚ) ≤ η*L)
    (hη : η ≤ 1/32) (hL : 0 ≤ L)
    (hl : ∀ k, (Coin.count (tests I f k) zs bits : ℚ) ≤ (1-5*η)*L) :
    checked d η L (T.trace f zs bits T.ids) := by
  apply check_comparison (T.ordered f zs bits _ T.sorted) hm hd
  intro c t
  let s := univ.filter fun i => T.first i ≤ t
  by_cases hn : s.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image s T.first hn
    have hu := (mem_filter.mp hj).2
    have he (xs : List ι) : live c t (T.trace f zs bits xs) ≤
        live c (T.first j) (T.trace f zs bits xs) := by
      induction xs with
      | nil => exact le_rfl
      | cons i xs ih =>
        rw [trace]
        cases f i with
        | none => exact ih
        | some a =>
          rw [live,live]
          apply Nat.add_le_add ih
          split
          · rename_i h
            have hi := hmax i (mem_filter.mpr ⟨mem_univ i,h.2.1⟩)
            rw [ite_eq_left ⟨h.1,hi,hu.trans h.2.2⟩]
          · exact Nat.zero_le _
    have hb := hl (c,j)
    rw [← T.token_count f zs bits c j] at hb
    exact (show (live c t (T.trace f zs bits T.ids):ℚ) ≤
      live c (T.first j) (T.trace f zs bits T.ids) by exact_mod_cast he _).trans hb
  · have he (xs : List ι) : live c t (T.trace f zs bits xs) = 0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        have ht : ¬ T.first i ≤ t := fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩
        cases h : f i <;> simp [trace,h,live,action,ht,ih]
    rw [he,Nat.cast_zero]
    exact mul_nonneg (by linarith) hL

theorem safe {η L : ℚ} {d : ℕ} (hm : m ≤ 2^d)
    (hη : η ≤ 1/32) (hL : 0 ≤ L)
    (hc : checked d η L (T.trace f zs bits T.ids)) (k : κ × ι) :
    (Coin.count (tests I f k) zs bits:ℚ) ≤ (1-4*η)*L := by
  rcases k with ⟨c,j⟩
  rw [← T.token_count f zs bits c j]
  exact checked_safe (T.ordered f zs bits _ T.sorted) hm hc hη hL c _

end Schedule
end SAP.Cells
