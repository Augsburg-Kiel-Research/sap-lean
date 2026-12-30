/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointPalette

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Color

variable (X : Instance ι) (V : Finset ι) (i j : ι → ℕ)

def kept (f : Paint) := V.filter (fun k => pair (i k) (j k) f)

theorem weight (L : List Paint) :
    (L.map fun f => X.value (kept V i j f)).sum =
      ∑ k ∈ V, (L.countP (pair (i k) (j k)):ℚ) * X.profit k := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.map_cons,List.sum_cons,ih,Instance.value,kept,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [List.countP_cons]
    split <;> simp [add_mul,add_comm]

theorem some_ge {α : Type} (L : List α) (h : 0 < L.length) (w : α → ℚ) (z : ℚ)
    (he : (L.length:ℚ)*z ≤ (L.map w).sum) : ∃ f ∈ L, z ≤ w f := by
  suffices aux : ∀ l : List α, 0 < l.length → (∀ f ∈ l, w f < z) →
      (l.map w).sum < (l.length:ℚ)*z by
    by_contra! e
    exact (aux L h e).not_ge he
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro _ e
    have ha := e a List.mem_cons_self
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rcases l with _|⟨b,l⟩
    · simpa using ha
    rw [add_comm]
    exact add_lt_add (ih (by simp) (fun f hf => e f (List.mem_cons_of_mem _ hf))) ha

theorem select (n : ℕ) (hi : ∀ k ∈ V, i k < n) (hj : ∀ k ∈ V, j k < n)
    (ne : ∀ k ∈ V, i k ≠ j k) :
    ∃ f ∈ family n, X.value V ≤ 4*X.value (kept V i j f) := by
  let L := family n
  have he : (L.length:ℚ)*X.value V = 4*(L.map fun f => X.value (kept V i j f)).sum := by
    rw [weight,Instance.value,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [← mul_assoc,← Nat.cast_ofNat (n := 4),← Nat.cast_mul,count (hi k hk) (hj k hk) (ne k hk)]
  obtain ⟨f,hf,h⟩ := some_ge L (family_size n).1 (fun f => X.value (kept V i j f)) (X.value V/4)
    (by linarith only [he])
  exact ⟨f,hf,by linarith only [h]⟩

end Color
end SAP.Joint
