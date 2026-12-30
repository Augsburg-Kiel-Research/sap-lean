/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsFixedOutput

@[expose] public section

/-!
# All guesses on a fixed path

If the most profitable supported task exceeds the comparison value, use
the same task at unit weight as the comparison for its own guess.
Consequently the algorithm needs no fractional optimizer, even in the proof.
-/

namespace SAP.Cells.Fixed.Config
open Finset

variable {ι : Type} {I : Instance ι} {m k : ℕ} (C : Config I m k)
    [Fintype ι] [DecidableEq ι]

def guess (i : ι) : Config I m k := { C with P := I.profit i, price := I.profit_nonneg i }

def better (a b : Config I m k) : Config I m k :=
  if I.value b.answer ≤ I.value a.answer then a else b

def select : List ι → Config I m k
  | [] => C
  | i::xs => better (C.guess i) (select xs)

def best := C.select C.T.ids

theorem selected (xs : List ι) :
    C.select xs = C ∨ ∃ i ∈ xs, C.select xs = C.guess i := by
  induction xs with
  | nil => exact .inl rfl
  | cons i xs ih =>
    rw [select,better]
    split
    · exact .inr ⟨i,List.mem_cons_self,rfl⟩
    · rcases ih with h|⟨j,hj,h⟩
      · exact .inl h
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,h⟩

theorem above (xs : List ι) (i : ι) (hi : i ∈ xs) :
    I.value (C.guess i).answer ≤ I.value (C.select xs).answer := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [select,better]
    split
    · rename_i h
      rcases List.mem_cons.mp hi with rfl|hi
      · exact le_rfl
      · exact (ih hi).trans h
    · rename_i h
      rcases List.mem_cons.mp hi with rfl|hi
      · exact le_of_not_ge h
      · exact ih hi

theorem best_approx {x : ι → Fin k → ℚ} (A : Fractional I C.width C.η x)
    (allow : ∀ i c, 0 < x i c → C.permit i c = true)
    (hi : Fintype.card ι ≤ C.N) (hk : k ≤ C.N) :
    (1-11*C.η)*fractionalValue I x ≤ I.value C.best.answer := by
  let s := univ.filter fun i => ∃ c, 0 < x i c
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi',hmax⟩ := exists_max_image s I.profit hn
    obtain ⟨c,hc⟩ := (mem_filter.mp hi').2
    have cap (j : ι) (d : Fin k) (h : 0 < x j d) : I.profit j ≤ (C.guess i).P :=
      hmax _ (mem_filter.mpr ⟨mem_univ _,d,h⟩)
    apply le_trans _ (C.above _ i (C.T.all i))
    rcases le_total (I.profit i) (fractionalValue I x) with h|h
    · exact (C.guess i).comparison A allow cap h hi hk
    · have hpos : 0 ≤ 1-11*C.η := by linarith [C.upper]
      have hsub (j : ι) (d : Fin k) (h : 0 < singletonWeight i c j d) : 0 < x j d := by
        by_cases he : j = i ∧ d = c
        · obtain ⟨rfl,rfl⟩ := he
          exact hc
        · simp [singletonWeight,he] at h
      have ht := (C.guess i).comparison (A.single C.upper hc)
        (fun j d h => allow j d (hsub j d h)) (fun j d h => cap j d (hsub j d h))
        (single_profit I i c).symm.le hi hk
      rw [single_profit] at ht
      exact (mul_le_mul_of_nonneg_left h hpos).trans ht
  · have hx (i : ι) (c : Fin k) : x i c = 0 := by
      exact le_antisymm (le_of_not_gt fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ _,c,h⟩⟩)
        (A.nonneg i c)
    simpa [fractionalValue,hx] using I.value_nonneg C.best.answer

theorem best_parameters :
    C.best.width = C.width ∧ C.best.permit = C.permit ∧ C.best.η = C.η ∧
    C.best.T = C.T ∧ C.best.N = C.N := by
  unfold best
  rcases C.selected C.T.ids with h|⟨i,_,h⟩ <;> rw [h] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end SAP.Cells.Fixed.Config
