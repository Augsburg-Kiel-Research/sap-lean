/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeEighth

@[expose] public section

/-!
# A weak comparison within each band

Independently choose the best of 200 lane trials and the single-cell
trial. This gives the coefficient 1/3216 for tasks no taller than one
quarter of their original minimum slack.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Cells

variable {ι : Type} [LinearOrder ι]
    {X : Instance ι} {rows a : Answer ι} {s : Finset ι} {n : ℤ}

def Sound (X : Instance ι) (rows a : Answer ι) (n : ℤ) (b : Answer ι) : Prop :=
  X.Valid b ∧ ∀ i ∈ b.tasks, Eligible X rows a n i ∧
    lo X n ≤ b.addr i ∧ b.addr i + X.height i ≤ lo X n + size n

omit [LinearOrder ι] in
theorem best_sound {xs : List (Answer ι)} (h : ∀ b ∈ xs, Sound X rows a n b) :
    Sound X rows a n (X.best xs) := by
  induction xs with
  | nil => exact ⟨X.skip_valid,by simp [Instance.best,Instance.skip]⟩
  | cons b xs ih =>
    rw [Instance.best,Instance.better]
    split
    · exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    · exact h b List.mem_cons_self

omit [LinearOrder ι] in
theorem dyadic_lanes (k : ℕ) {q : ℚ}
    (h : ∀ j < k, ∀ u ⊆ s, (∀ i ∈ u, InClass X n (2^j) i) → X.value u ≤ q)
    (ht : ∀ i ∈ s, size n < (2:ℚ)^k * X.height i)
    (hs : ∀ i ∈ s, X.height i ≤ size n) : X.value s ≤ k*q := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := ht i hi
      rw [pow_zero,one_mul] at this
      exact this.not_ge (hs i hi)
    simp [he,Instance.value]
  | succ k ih =>
    let f (i : ι) := size n < (2:ℚ)^k * X.height i
    have hu := ih (s := s.filter f) (fun j hj u hu =>
      h j (by omega) u (hu.trans (filter_subset _ _))) (fun _ hi => (mem_filter.mp hi).2)
      (fun i hi => hs i (mem_filter.mp hi).1)
    have hv : X.value (s.filter fun i => ¬ f i) ≤ q := by
      apply h k (by omega) _ (filter_subset _ _)
      intro i hi
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      have hl := ht i hi'
      rw [pow_succ',mul_assoc] at hl
      unfold InClass
      rw [Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
      exact ⟨hl,le_of_not_gt he⟩
    have he : X.value (s.filter f) + X.value (s.filter fun i => ¬ f i) = X.value s :=
      sum_filter_add_sum_filter_not _ _ _
    rw [← he,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add hu hv

variable [Fintype ι] {m : ℕ} (T : Schedule X m)

def bandList (rows a : Answer ι) (n : ℤ) (k : ℕ) :=
  (⟨chosen T rows a n,within T rows a n⟩ : Answer ι) ::
    (List.range k).map (fun j => sweep T rows a (2^j) n)

def bandBest (rows a : Answer ι) (n : ℤ) := X.best (bandList T rows a n 200)

theorem bandBest_sound (rows a : Answer ι) (hn : n ∈ levels X rows) :
    Sound X rows a n (bandBest T rows a n) := by
  apply best_sound
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact within_spec T rows a hn
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact sweep_valid T rows a _ n

theorem bandBest_bound (hn : n ∈ levels X rows)
    (h : Load X rows s) (hg : ∀ i ∈ s, bucket X rows i = n)
    (ht : ∀ i ∈ s, 4*X.height i ≤ width X rows i) (ho : Offered X rows a s) :
    X.value s ≤ 3216*X.value (bandBest T rows a n).tasks := by
  let u := s.filter (TinyEnough X n)
  let v := s.filter (fun i => ¬ TinyEnough X n i)
  let V := X.value (bandBest T rows a n).tasks
  have us : u ⊆ s := filter_subset _ _
  have vs : v ⊆ s := filter_subset _ _
  have hu : X.value u ≤ 16*V := by
    have he : X.value (chosen T rows a n) ≤ V := X.le_best
      (as := bandList T rows a n 200) (a := ⟨chosen T rows a n,within T rows a n⟩)
      List.mem_cons_self
    exact (eighth_bound T (h.restrict us) (fun i hi => hg i (us hi))
      (fun _ hi => (mem_filter.mp hi).2) (ho.restrict us)).trans
        (mul_le_mul_of_nonneg_left he (by norm_num))
  have hv : X.value v ≤ (200:ℕ)*(16*V) := by
    apply dyadic_lanes (n := n) 200
    · intro j hj w hw hc
      have ws := hw.trans vs
      have he : X.value (sweep T rows a (2^j) n).tasks ≤ V :=
        X.le_best (as := bandList T rows a n 200)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
      exact (lane_bound T (by positivity) hn (h.restrict ws) (fun i hi => hg i (ws hi))
        hc (ho.restrict ws)).trans (mul_le_mul_of_nonneg_left he (by norm_num))
    · intro i hi
      exact lt_of_not_ge (mem_filter.mp hi).2
    · intro i hi
      have hl := (Tiny.bracket (h.pos (vs hi))).2
      change width X rows i < 2*Tiny.pow2 (bucket X rows i) at hl
      rw [hg i (vs hi)] at hl
      unfold size
      linarith only [hl,ht i (vs hi)]
  have he : X.value u + X.value v = X.value s := sum_filter_add_sum_filter_not _ _ _
  change X.value s ≤ 3216*V
  norm_num at hv
  linarith only [hu,hv,he]

end SAP.Quantitative.Rows.Bands
