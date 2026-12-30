/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersWalk

@[expose] public section

/-!
# Controller data fixed by the boundary states

The past and future propagation lemmas are applied separately to each
controller whose minimum falls below the higher groups. An absent
controller admits the same low cells as a high one.
-/
namespace SAP.Mixed.Controls
open Cells
open Quantitative.Cutoff (e)

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)
    {s : State K m} {xs ys : List (Arc K m)} {x y : Arc K m} {d : Bool}

variable [DecidableEq ι] [DecidableEq K] {a : ℕ} {g : ℤ}

omit [DecidableEq ι] [DecidableEq K] in
theorem scalar_le (f : Frame K) : C.scalar f ≤ C.radius := by
  have hh (d) : C.levels f d ≤ C.radius := by
    unfold levels
    cases f d
    · exact le_rfl
    · exact C.top _
  exact max_le (hh _) (hh _)

omit [DecidableEq K] in
theorem allowance (h : C.Good T x) (d : Bool) :
    e*C.levels x.2 d/2 ≤ C.free x.2 d := by
  unfold levels free
  cases hm : x.2 d with
  | none =>
    change e*C.radius/2 ≤ C.radius
    have hl : e ≤ 1/32 := Tiny.trial.small
    linarith only [mul_le_mul_of_nonneg_right hl C.positive,C.positive]
  | some j => exact (h d j hm).2.2.2.2.2.1

variable [Fintype ι]

theorem same_low (hx : (C.sweep T).walk s xs) (hy : (C.sweep T).walk s ys)
    (he : (C.sweep T).finish s xs = (C.sweep T).finish s ys)
    (ht : xs.map Prod.fst = ys.map Prod.fst)
    (high : ∀ x ∈ xs, High a g (C.scalar x.2)) (hm : x ∈ xs) (hn : y ∈ ys)
    (hxy : x.1 = y.1) (low : ¬ High a g (C.levels x.2 d)) :
    x.2 d = y.2 d := by
  cases hj : x.2 d with
  | none =>
    exfalso
    have h₀ := C.scalar_le x.2
    apply low
    rw [levels,hj]
    exact (high x hm).of_le h₀
  | some j =>
    have hlow : ¬High a g (C.limit j) := by simpa [levels,hj] using low
    have hp : C.Past d j s s := fun h _ => h
    have hf : C.Future d j ((C.sweep T).finish s xs) ((C.sweep T).finish s ys) := by
      rw [he]; exact fun h _ => h
    exact (Option.mem_def.mp ((C.propagate T hx hy ht high hlow hp hf).2 x hm y hn hxy hj)).symm

theorem fixed : (C.profile X m).Fixed a (C.sweep T) := by
  intro g s xs ys hx hy he ht hu hv x hm y hn hxy d
  change (C.levels x.2 d = C.levels y.2 d ∧ C.free x.2 d = C.free y.2 d) ∨ _
  by_cases hh : High a g (C.levels x.2 d)
  · by_cases hh' : High a g (C.levels y.2 d)
    · exact Or.inr ⟨⟨hh,C.allowance T (C.legal T hx hm) d⟩,
        ⟨hh',C.allowance T (C.legal T hy hn) d⟩⟩
    · have h := C.same_low T hy hx he.symm ht.symm hv hn hm hxy.symm hh'
      exact Or.inl (by simp [levels,free,h])
  · have h := C.same_low T hx hy he ht hu hm hn hxy hh
    exact Or.inl (by simp [levels,free,h])

end SAP.Mixed.Controls
