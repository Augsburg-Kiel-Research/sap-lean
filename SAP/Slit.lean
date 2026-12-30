/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Pair each bottom slit with its reflection in the top band.
A medium task can hit only one band. Spacing the slits by twice their width
lets a small task hit at most one slit in its band. -/
namespace SAP.Slit
open Finset
variable {ι : Type} {X : Instance ι} {s : Finset ι} {y : ι → ℝ}
  {l w C : ℝ} {n : ℕ}

noncomputable section

def Safe (X : Instance ι) (y : ι → ℝ) (w l : ℝ) (i : ι) : Prop :=
  y i + X.height i ≤ l ∨ l + w ≤ y i

instance safeDec (X : Instance ι) (y : ι → ℝ) (w l : ℝ) :
    DecidablePred (Safe X y w l) := by intro i; unfold Safe; infer_instance

def keep (X : Instance ι) (s : Finset ι) (y : ι → ℝ) (w l : ℝ) :=
  s.filter (Safe X y w l)

def close (X : Instance ι) (y : ι → ℝ) (w l : ℝ) (i : ι) :=
  if y i + X.height i ≤ l then y i else y i - w

theorem closed (hy : X.Fits s y) (hw : 0 ≤ w) (hl : 0 ≤ l) (ht : l+w ≤ X.capacity) :
    let t := keep X s y w l
    let x := close X y w l
    X.Fits t x ∧ ∀ i ∈ t, x i + X.height i ≤ X.capacity - w := by
  have side (i : ι) (hi : i ∈ keep X s y w l) :
      y i + X.height i ≤ l ∧ close X y w l i = y i ∨
      l + w ≤ y i ∧ close X y w l i = y i - w := by
    obtain ⟨_,hs⟩ := mem_filter.mp hi
    unfold close
    split
    · exact Or.inl ⟨by assumption,rfl⟩
    · exact Or.inr ⟨hs.resolve_left (by assumption),rfl⟩
  have top (i : ι) (hi : i ∈ keep X s y w l) :
      close X y w l i + X.height i ≤ X.capacity - w := by
    have old := hy.top i (mem_filter.mp hi).1
    rcases side i hi with ⟨_,e⟩ | ⟨_,e⟩ <;> rw [e] <;> linarith
  have step (i : ι) (hi : i ∈ keep X s y w l) (j : ι) (hj : j ∈ keep X s y w l)
      (he : y i + X.height i ≤ y j) : close X y w l i + X.height i ≤ close X y w l j := by
    rcases side i hi with ⟨_,e⟩ | ⟨_,e⟩ <;> rcases side j hj with ⟨_,f⟩ | ⟨_,f⟩ <;>
      rw [e,f] <;> linarith
  refine ⟨⟨?_,fun i hi => (top i hi).trans (sub_le_self _ hw),?_⟩,top⟩
  · intro i hi
    rcases side i hi with ⟨_,e⟩ | ⟨_,e⟩
    · rw [e]; exact hy.bottom i (mem_filter.mp hi).1
    · rw [e]; linarith
  · intro i hi j hj ne hm
    exact (hy.sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne hm).imp
      (step i hi j hj) (step j hj i hi)

def low (w : ℝ) (k : ℕ) := 2*k*w
def high (C w : ℝ) (k : ℕ) := C - w - low w k

theorem spacing {i j : ℕ} (hw : 0 < w) (h : i < j) : low w i + 2*w ≤ low w j := by
  have h' : (i : ℝ)+1 ≤ j := by exact_mod_cast h
  unfold low
  linarith [mul_le_mul_of_nonneg_right h' hw.le]

theorem band {k : ℕ} (hw : 0 < w) (hk : k ∈ range n) :
    0 ≤ low w k ∧ low w k + w ≤ 2*n*w := by
  have hs := spacing hw (mem_range.mp hk)
  unfold low at *
  exact ⟨by positivity,by linarith⟩

def earned (X : Instance ι) (y : ι → ℝ) (w l : ℝ) (i : ι) : ℚ :=
  if Safe X y w l i then X.profit i else 0

theorem individual {i : ι} (h : (X.height i : ℝ) ≤ w) (z : ℕ → ℝ)
    (sep : ∀ j k, j < k → z j + 2*w ≤ z k ∨ z k + 2*w ≤ z j) :
    (n-1 : ℚ) * X.profit i ≤ ∑ k ∈ range n, earned X y w (z k) i := by
  let loss (k : ℕ) := X.profit i - earned X y w (z k) i
  have one : ∑ k ∈ range n, loss k ≤ X.profit i := by
    by_cases ex : ∃ k ∈ range n, ¬ Safe X y w (z k) i
    · obtain ⟨k,hk,hk'⟩ := ex
      rw [sum_eq_single_of_mem k hk]
      · simp [loss,earned,hk']
      intro j _ hj
      have hs : Safe X y w (z j) i := by
        by_contra he
        have hsep : z j + 2*w ≤ z k ∨ z k + 2*w ≤ z j :=
          (lt_or_gt_of_ne hj).elim (sep j k) (fun d => (sep k j d).symm)
        unfold Safe at he hk'
        push Not at he hk'
        rcases hsep with d | d <;> linarith
      simp [loss,earned,hs]
    · push Not at ex
      rw [sum_eq_zero (fun k hk => by simp [loss,earned,ex k hk])]
      exact X.profit_nonneg i
  simp only [loss,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at one
  linarith

def share (X : Instance ι) (n : ℕ) (w : ℝ) (i : ι) : ℚ :=
  if (X.height i : ℝ) ≤ w then (1-1/n)*X.profit i else X.profit i/2

theorem survival {i : ι} (hw : 0 < w) (hn : 0 < n) (h : (X.height i : ℝ) ≤ C-4*n*w) :
    (2*n:ℚ)*share X n w i ≤
      ∑ k ∈ range n, (earned X y w (low w k) i + earned X y w (high C w k) i) := by
  rw [share]
  split
  next hsmall =>
    rw [sum_add_distrib]
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have e : (2*n:ℚ)*((1-1/n)*X.profit i) = (n-1 : ℚ)*X.profit i + (n-1 : ℚ)*X.profit i := by
      field_simp
      ring
    rw [e]
    refine add_le_add (individual hsmall _ (fun j k hj => Or.inl (spacing hw hj)))
      (individual hsmall _ ?_)
    intro j k hj
    exact Or.inr (by unfold high; linarith [spacing hw hj])
  next =>
    have e : (2*n:ℚ)*(X.profit i/2) = ∑ _k ∈ range n, X.profit i := by
      rw [sum_const,card_range,nsmul_eq_mul]
      ring
    rw [e]
    apply sum_le_sum
    intro k hk
    have hs : Safe X y w (low w k) i ∨ Safe X y w (high C w k) i := by
      unfold Safe high
      by_contra! hh
      linarith [(band hw hk).2]
    have hp := X.profit_nonneg i
    unfold earned
    split <;> split <;> first | linarith | tauto

theorem good_slit (hy : X.Fits s y) (hw : 0 < w) (hn : 0 < n)
    (hc : 4*n*w ≤ X.capacity) (hh : ∀ i ∈ s, (X.height i : ℝ) ≤ X.capacity-4*n*w) :
    ∃ (t : Finset ι) (x : ι → ℝ), t ⊆ s ∧ X.Fits t x ∧
      (∀ i ∈ t, x i + X.height i ≤ X.capacity - w) ∧
      ∑ i ∈ s, share X n w i ≤ X.value t := by
  let V := ∑ i ∈ s, share X n w i
  let P (l : ℝ) := X.value (keep X s y w l)
  have he (l : ℝ) : P l = ∑ i ∈ s, earned X y w l i := by
    simp only [P,Instance.value,keep,sum_filter,earned]
  have avg : ∑ _k ∈ range n, 2*V ≤
      ∑ k ∈ range n, (P (low w k) + P (high X.capacity w k)) := by
    simp only [he,← sum_add_distrib]
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_comm (n : ℚ) 2,
      sum_comm]
    unfold V
    rw [mul_sum]
    exact sum_le_sum fun i hi => survival hw hn (hh i hi)
  obtain ⟨k,hk,hp⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne') avg
  obtain ⟨hl,hu⟩ := band hw hk
  have use (l : ℝ) (h₁ : 0 ≤ l) (h₂ : l+w ≤ X.capacity) (h₃ : V ≤ P l) :
      ∃ (t : Finset ι) (x : ι → ℝ), t ⊆ s ∧ X.Fits t x ∧
        (∀ i ∈ t, x i + X.height i ≤ X.capacity - w) ∧ V ≤ X.value t := by
    obtain ⟨hfit,htop⟩ := closed hy hw.le h₁ h₂
    exact ⟨_,_,filter_subset _ _,hfit,htop,h₃⟩
  by_cases h : V ≤ P (low w k)
  · exact use _ hl (by linarith) h
  · exact use (high X.capacity w k) (by unfold high; linarith)
      (by unfold high; linarith) (by linarith)

end
end SAP.Slit
