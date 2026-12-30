/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Layering

@[expose] public section

/-! First delete one layer per strip. The surviving graph has a bounded
elimination width. A second deletion turns this into a path bound. -/
namespace SAP.Contact
open Finset
variable {α : Type} [Fintype α] {R : α → α → Prop} {s : Finset α}

def colors (m : ℕ) := ((3*m)*m)^(3*m)

theorem Layering.color (A : Layering R s) (X : Instance α) {m : ℕ} (hm : 0 < m) :
    ∃ (u : Finset α) (c : α → ℕ), u ⊆ s ∧ Centered R u (colors m) c ∧
      (m : ℚ)*(X.value s - X.value u) ≤ 2*X.value s := by
  obtain ⟨t,z,ts,keep,l₁⟩ := cheap X s A.d hm
  obtain ⟨r,o⟩ := A.order m z hm
  obtain ⟨u,c,ut,h,l₂⟩ := (o.restrict ts).color X (show 0 < 3*m*m by positivity)
  have relate (i) (hi : i ∈ u) (j) (hj : j ∈ u) (e : R i j) : A.same m z i j := by
    obtain ⟨a,b⟩ := A.step i j e
    exact ⟨period_eq (keep _ (ut hi)) (keep _ (ut hj)) (by omega) (by omega),A.cover i j e⟩
  refine ⟨u,c,ut.trans ts,⟨h.range,?_⟩,?_⟩
  · intro v hv ne con
    exact h.center v hv ne (con.weaken (fun i hi j hj => relate i (hv hi) j (hv hj)))
  · have aux : (m : ℚ)*(X.value t - X.value u) ≤ X.value t := by
      rw [Nat.cast_mul,mul_assoc] at l₂
      exact le_of_mul_le_mul_left l₂ (by positivity)
    linarith only [l₁,aux,X.value_mono ts]

def depth (n : ℕ) := 2 ^ colors (2*n)

theorem Layering.trim [DecidableEq α] {X : Instance α} {y : α → ℝ} {τ : ℚ}
    (A : Layering (fun i j => edge X s y τ j i) s) {n : ℕ} (hn : 0 < n) :
    Trim X s y τ (1/n) (depth n) := by
  obtain ⟨t,c,sub,h,loss⟩ := A.color X (show 0 < 2*n by positivity)
  refine ⟨t,sub,h.short (fun _ _ e => ⟨sub e.1,sub e.2.1,e.2.2⟩),?_⟩
  have pos : 0 < (n : ℚ) := by positivity
  push_cast at loss
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,mul_sub,mul_one,mul_one_div_cancel pos.ne']
  linarith only [loss]

end SAP.Contact
