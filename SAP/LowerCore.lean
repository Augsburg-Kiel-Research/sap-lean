/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerFrameYes

@[expose] public section

/-! # Sufficient conditions for combining local Yes layouts -/

namespace SAP.Lower.Gadget
open Finset
variable {n m P : ℕ} (G : Gadget n m P) {j l : Job n m P}

def addAux (keep : Finset (Fin (n-1))) : Job n m P → Bool
  | .bar i => decide (i ∈ keep)
  | j => !(useful j)

def support (m P : ℕ) (keep : Finset (Fin (n-1))) : Finset (Job n m P) :=
  univ.filter fun j => addAux keep j

theorem support_aux {keep : Finset (Fin (n-1))} (h : j ∈ support m P keep) : useful j = false := by
  have he := (mem_filter.mp h).2
  cases j <;> first | rfl | contradiction

theorem support_sum (keep : Finset (Fin (n-1))) :
    G.raw.value (support m P keep) =
    2*u*n+3+2*v*n + 2*((n : ℚ)-1)+keep.card := by
  change (support m P keep).sum G.profit = _
  rw [support,sum_filter,sum_jobs]
  have h₁ : ((n-1 : ℕ) : ℚ) = n-1 := by rw [Nat.cast_sub G.positive,Nat.cast_one]
  simp [addAux,profit,useful,h₁]
  ring

structure Core (keep : Finset (Fin (n-1))) where
  jobs : Finset (Job n m P)
  addr : Job n m P → ℚ
  elig : ∀ j ∈ jobs, useful j = true
  lo : ∀ j ∈ jobs, anchor n ≤ addr j
  hi : ∀ j ∈ jobs, addr j+G.height j ≤ wall n 0
  guard : ∀ j ∈ jobs, ∀ i : Fin (n-1), start j < 2*i.val+3 → lowerGuard n i ≤ addr j
  bar : ∀ j ∈ jobs, ∀ i ∈ keep, G.separate j (.bar i) (addr j) (lowerGuard n i)
  pair : ∀ j ∈ jobs, ∀ l ∈ jobs, j ≠ l → G.overlap j l → G.separate j l (addr j) (addr l)

namespace Core
variable {G : Gadget n m P} {keep : Finset (Fin (n-1))} (C : G.Core keep)

theorem cross (hj : j ∈ C.jobs) (hl : l ∈ support m P keep) (ht : G.overlap j l) :
    G.separate j l (C.addr j) (aux l) := by
  have he := C.elig j hj
  have ht' : 1 ≤ start j ∧ G.stop j ≤ 3*n+m+2 := by
    have hn := G.positive
    cases j with
    | h i =>
        have hr := G.last (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
        simp only [start,stop];omega
    | _ => first | contradiction | (simp only [start,stop];omega)
  have he' := support_aux hl
  cases l with
  | upper => exact Or.inl (C.hi j hj)
  | lower => exact Or.inr (by simpa only [aux,height,zero_add] using C.lo j hj)
  | upperComplement | lowerComplement | endGuard _ =>
      have hn := G.positive
      simp only [overlap,start,stop] at ht ht'
      omega
  | bar i => exact C.bar j hj i (by simpa [addAux] using (mem_filter.mp hl).2)
  | startGuard i =>
      right
      simp only [aux,height,zero_add]
      exact C.guard j hj i ht.1
  | _ => contradiction

def placed (j : Job n m P) := if useful j then C.addr j else aux j

theorem placed_bounds (hj : j ∈ C.jobs ∪ support m P keep) :
    0 ≤ C.placed j ∧ C.placed j + G.height j ≤ G.raw.capacity := by
  rcases mem_union.mp hj with h|h
  · have ha : 0 < anchor n := G.widths_positive .upper
    have hc : G.raw.capacity = wall n 0+anchor n := by
      change 2*anchor n + gapWidth n (Icc 1 n) = anchor n+gapWidth n (Icc 1 n)+anchor n
      ring
    simp only [placed,C.elig j h,ite_true]
    exact ⟨ha.le.trans (C.lo j h),(C.hi j h).trans (by linarith)⟩
  · simpa only [placed,support_aux h,Bool.false_eq_true,ite_false] using G.aux_bounds (support_aux h)

theorem placed_separate (hj : j ∈ C.jobs ∪ support m P keep) (hl : l ∈ C.jobs ∪ support m P keep)
    (hne : j ≠ l) (ht : G.overlap j l) : G.separate j l (C.placed j) (C.placed l) := by
  rcases mem_union.mp hj with h₁|h₁ <;> rcases mem_union.mp hl with h₂|h₂
  · simpa [placed,C.elig j h₁,C.elig l h₂] using C.pair j h₁ l h₂ hne ht
  · simpa [placed,C.elig j h₁,support_aux h₂] using C.cross h₁ h₂ ht
  · simpa [placed,support_aux h₁,C.elig l h₂] using separate.symm G (C.cross h₂ h₁ (overlap.symm G ht))
  · simpa [placed,support_aux h₁,support_aux h₂] using
      G.aux_sep (support_aux h₁) (support_aux h₂) hne ht

theorem feasible : G.raw.Feasible (C.jobs ∪ support m P keep) := by
  refine ⟨fun j => C.placed j,fun _ hj => Rat.cast_nonneg.mpr (C.placed_bounds hj).1,?_,?_⟩
  · intro j hj
    rw [← Rat.cast_add]
    exact Rat.cast_le.mpr (C.placed_bounds hj).2
  · intro j hj l hl hne hm
    have ht : G.overlap j l := ⟨Nat.cast_lt.mp hm.1,Nat.cast_lt.mp hm.2⟩
    rw [← Rat.cast_add,← Rat.cast_add]
    exact (C.placed_separate hj hl hne ht).imp Rat.cast_le.mpr Rat.cast_le.mpr

theorem value :
    G.raw.value (C.jobs ∪ support m P keep) =
    G.raw.value C.jobs + (2*u*n+3+2*v*n + 2*((n : ℚ)-1)+keep.card) := by
  have hd : Disjoint C.jobs (support m P keep) :=
    disjoint_left.mpr fun j hj hs => by have := (C.elig j hj).symm.trans (support_aux hs);contradiction
  rw [← G.support_sum keep]
  exact sum_union hd

end Core
end SAP.Lower.Gadget
