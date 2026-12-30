/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLeaves

@[expose] public section

/-!
# Discrete shifts of the middle-mark trials

A task crosses the consecutive marks numbered `a, ..., a+m-1`. Its first
mark has residue `r` under a given shift. It is assigned precisely when no
boundary is crossed and the central mark is crossed.
-/
namespace SAP.Quantitative.Shifts

open Finset

def Hit (d m r : ℕ) : Prop := 0 < r ∧ r ≤ d ∧ d < r+m ∧ r+m ≤ 2*d

instance (d m r : ℕ) : Decidable (Hit d m r) := by unfold Hit; infer_instance

theorem count (d m : ℕ) (hd : 0 < d) :
    ((range (2*d)).filter (Hit d m)).card = min m (2*d-m) := by
  let shift (r : ℕ) := r+(d-m)+1
  have he : (range (2*d)).filter (Hit d m) =
      (range (min m (2*d-m))).image shift := by
    ext r
    simp only [mem_filter,mem_range,Hit,mem_image,shift]
    constructor
    · intro h
      exact ⟨r-(d-m)-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  rw [he,card_image_of_injective _ (fun i j h => by unfold shift at h; omega),card_range]

theorem rotate_inverse {B i : ℕ} (a : ℕ) (hi : i < B) :
    ((i+a)%B + (B-a%B))%B = i := by
  rw [Nat.mod_add_mod,← Nat.mod_add_mod (i+a) B (B-a%B),← Nat.add_mod_mod i a B,
    Nat.mod_add_mod,add_assoc,Nat.add_sub_of_le (Nat.mod_lt a (by omega : 0 < B)).le,
    Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem rotate {B : ℕ} (hB : 0 < B) (a : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range B, f ((i+a)%B)) = ∑ i ∈ range B, f i := by
  refine sum_bij' (fun i _ => (i+a)%B) (fun j _ => (j+(B-a%B))%B)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hB))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hB)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact rotate_inverse a (mem_range.mp hi)
  · intro i hi
    rw [Nat.mod_add_mod,add_right_comm,← Nat.mod_add_mod (i+a) B (B-a%B)]
    exact rotate_inverse a (mem_range.mp hi)

theorem count_hit {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ((min m (2*d-m) : ℕ) : ℝ) = ((2*d:ℕ):ℝ)*hit (2*d) m := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : 0 < (2:ℝ)*d := by positivity
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have half : (m:ℝ)/(2*d) ≤ 1 - (m:ℝ)/(2*d) ↔ (m:ℝ) ≤ d := by
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hb]
    constructor <;> intro <;> linarith
  unfold hit
  rw [Nat.cast_mul,Nat.cast_ofNat]
  by_cases h : m ≤ d
  · have h' : (m:ℝ) ≤ d := Nat.cast_le.mpr h
    rw [min_eq_left (by omega : m ≤ 2*d-m),min_eq_left (half.mpr h'),
        max_eq_right (div_nonneg hm hb.le),mul_div_cancel₀ _ hb.ne']
  · have h' : ¬ (m:ℝ) ≤ d := fun he => h (Nat.cast_le.mp he)
    rw [min_eq_right (by omega : 2*d-m ≤ m),min_eq_right (lt_of_not_ge (mt half.mp h')).le]
    by_cases h₂ : m ≤ 2*d
    · have h₂' : (m:ℝ) ≤ 2*d := by exact_mod_cast h₂
      rw [Nat.cast_sub h₂, Nat.cast_mul, Nat.cast_ofNat,
        max_eq_right (sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by simpa using h₂'))),
        mul_sub,mul_one,mul_div_cancel₀ _ hb.ne']
    · have h₂' : (2:ℝ)*d ≤ m := by exact_mod_cast (le_of_not_ge h₂)
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h₂),Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hb).mpr (by simpa using h₂'))),mul_zero]

theorem shifted_sum {d : ℕ} (hd : 0 < d) (m a : ℕ) (w : ℝ) :
    (∑ i ∈ range (2*d), if Hit d m ((i+a)%(2*d)) then w else 0) =
      ((2*d:ℕ):ℝ) * (w * hit (2*d) m) := by
  rw [rotate (show 0 < 2*d by omega) a (fun j => if Hit d m j then w else 0)]
  rw [← sum_filter,sum_const,nsmul_eq_mul,count d m hd,count_hit hd]
  ring

variable {ι : Type} (s : Finset ι) (start marks : ι → ℕ)

def block (d shift : ℕ) (i : ι) := (shift+start i)/(2*d)

def chosen (d shift : ℕ) := s.filter (fun i => Hit d (marks i) ((shift+start i)%(2*d)))

theorem exists_shift (profit : ι → ℝ) {d : ℕ} (hd : 0 < d) :
    ∃ u ∈ range (2*d), (∑ i ∈ s, profit i * hit (2*d) (marks i)) ≤
      ∑ i ∈ chosen s start marks d u, profit i := by
  have hne : (range (2*d)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  apply exists_le_of_sum_le hne
  rw [sum_const,card_range,nsmul_eq_mul,mul_sum]
  unfold chosen
  simp only [sum_filter]
  rw [sum_comm (s := range (2*d)) (t := s)]
  exact le_of_eq (sum_congr rfl fun i _ => (shifted_sum hd (marks i) (start i) (profit i)).symm)

def middle (d shift k : ℕ) := 2*d*k + d - shift

theorem middle_inside {d shift : ℕ} {i : ι} (hi : i ∈ chosen s start marks d shift) :
    start i ≤ middle d shift (block start d shift i) ∧
    middle d shift (block start d shift i) < start i + marks i := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := mem_filter.mp hi
  unfold middle block
  have := Nat.mod_add_div (shift+start i) (2*d)
  omega

theorem before {d shift : ℕ} {i j : ι} (hi : i ∈ chosen s start marks d shift)
    (hj : j ∈ chosen s start marks d shift) (hk : block start d shift i < block start d shift j) :
    start i + marks i < start j ∧ start i < start j := by
  obtain ⟨_,hi₁,hi₂,hi₃,hi₄⟩ := mem_filter.mp hi
  obtain ⟨_,hj₁,hj₂,hj₃,hj₄⟩ := mem_filter.mp hj
  have h := Nat.mul_le_mul_left (2*d) (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at h
  unfold block at h
  have := Nat.mod_add_div (shift+start i) (2*d)
  have := Nat.mod_add_div (shift+start j) (2*d)
  omega

variable {s start marks} {X : Instance ι} {points : ℕ → ℚ}

structure Marked (X : Instance ι) (s : Finset ι) (start marks : ι → ℕ)
    (points : ℕ → ℚ) : Prop where
  mono : Monotone points
  active : ∀ i ∈ s, ∀ k, X.Active i (points k) ↔ start i ≤ k ∧ k < start i + marks i

theorem Marked.restrict (h : Marked X s start marks points) {t : Finset ι} (ht : t ⊆ s) :
    Marked X t start marks points := ⟨h.mono,fun i hi => h.active i (ht hi)⟩

theorem Marked.active_middle (h : Marked X s start marks points)
    {d shift : ℕ} {i : ι} (hi : i ∈ chosen s start marks d shift) :
    X.Active i (points (middle d shift (block start d shift i))) :=
  (h.active i (mem_filter.mp hi).1 _).mpr (middle_inside s start marks hi)

theorem Marked.ordered (h : Marked X s start marks points)
    {d shift : ℕ} {i j : ι} (hi : i ∈ chosen s start marks d shift)
    (hj : j ∈ chosen s start marks d shift) (hk : block start d shift i < block start d shift j) :
    X.stop i ≤ X.start j := by
  have ha := (before s start marks hi hj hk).1
  let k := start i + marks i
  have mi := middle_inside s start marks hi
  have mj := middle_inside s start marks hj
  have h₁ : X.start i ≤ points k := (h.active_middle hi).1.trans (h.mono mi.2.le)
  have h₂ : points k < X.stop j :=
    (h.mono (ha.le.trans mj.1)).trans_lt (h.active_middle hj).2
  have hlo : X.stop i ≤ points k := by
    by_contra! hlt
    have := ((h.active i (mem_filter.mp hi).1 k).mp ⟨h₁,hlt⟩).2
    exact (lt_irrefl k) this
  have hhi : points k ≤ X.start j := by
    by_contra! hlt
    have := ((h.active j (mem_filter.mp hj).1 k).mp ⟨hlt.le,h₂⟩).1
    exact ha.not_ge this
  exact hlo.trans hhi

theorem Marked.different (h : Marked X s start marks points)
    {d shift : ℕ} {i j : ι} (hi : i ∈ chosen s start marks d shift)
    (hj : j ∈ chosen s start marks d shift) (hne : block start d shift i ≠ block start d shift j) :
    ¬ X.Meet i j := by
  intro hm
  rcases lt_or_gt_of_ne hne with hk | hk
  · exact hm.2.not_ge (h.ordered hi hj hk)
  · exact hm.1.not_ge (h.ordered hj hi hk)

end SAP.Quantitative.Shifts
