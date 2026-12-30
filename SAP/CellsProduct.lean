/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-!
# Independent choices over finite alphabets

All weights are rational. Pinning one coordinate gives a product law
even when the prescribed value has probability zero. The resulting
identity for weighted sums does not divide by that probability.
-/

namespace SAP.Cells
open Finset

structure Choices (ι α : Type) [Fintype α] where
  p : ι → α → ℚ
  nonneg : ∀ i c, 0 ≤ p i c
  total : ∀ i, ∑ c, p i c = 1

namespace Choices
variable {ι α β : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (D : Choices ι α)

def mass (f : ι → α) := ∏ i, D.p i (f i)

def avg (g : (ι → α) → ℚ) : ℚ := ∑ f, D.mass f * g f

omit [DecidableEq α] [DecidableEq ι] in
theorem mass_nonneg (f : ι → α) : 0 ≤ D.mass f :=
  prod_nonneg fun i _ => D.nonneg i _

omit [DecidableEq α] in
theorem normalized : ∑ f, D.mass f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ => α) D.p]
  simp [D.total]

omit [DecidableEq α] in
theorem avg_const (r : ℚ) : D.avg (fun _ => r) = r := by
  rw [avg,← sum_mul,D.normalized,one_mul]

omit [DecidableEq α] in
theorem avg_mono {g h : (ι → α) → ℚ} (hg : ∀ f, g f ≤ h f) : D.avg g ≤ D.avg h :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (D.mass_nonneg _)

omit [DecidableEq α] in
theorem avg_scale (r : ℚ) (g : (ι → α) → ℚ) :
    D.avg (fun f => r * g f) = r * D.avg g := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq α] in
theorem avg_sub (g h : (ι → α) → ℚ) :
    D.avg (fun f => g f - h f) = D.avg g - D.avg h := by
  simp only [avg,mul_sub,sum_sub_distrib]

omit [DecidableEq α] in
theorem avg_sum [Fintype β] (g : β → (ι → α) → ℚ) :
    D.avg (fun f => ∑ j, g j f) = ∑ j, D.avg (g j) := by
  simp only [avg,mul_sum]
  exact sum_comm

omit [DecidableEq α] in
theorem exists_ge (g : (ι → α) → ℚ) :
    ∃ f, (∀ i, 0 < D.p i (f i)) ∧ D.avg g ≤ g f := by
  by_contra! h
  have hn : ∑ f, D.mass f ≠ 0 := by rw [D.normalized]; norm_num
  obtain ⟨f,hf,hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  have lt (y : ι → α) (hy : D.mass y ≠ 0) : D.mass y * g y < D.mass y * D.avg g := by
    refine mul_lt_mul_of_pos_left (h y ?_) (lt_of_le_of_ne (D.mass_nonneg _) hy.symm)
    exact fun i => lt_of_le_of_ne (D.nonneg _ _)
      ((prod_ne_zero_iff.mp hy) i (mem_univ i)).symm
  have bad : D.avg g < D.avg (fun _ => D.avg g) := by
    refine sum_lt_sum ?_ ⟨f,hf,lt f hp⟩
    intro y _
    by_cases hz : D.mass y = 0
    · simp [hz]
    · exact (lt y hz).le
  rw [avg_const] at bad
  exact (lt_irrefl _ bad)

def pin (i : ι) (c : α) : Choices ι α where
  p j a := if j = i then if a = c then 1 else 0 else D.p j a
  nonneg j a := by split <;> [split <;> norm_num; exact D.nonneg j a]
  total j := by by_cases hj : j = i <;> simp [hj,D.total]

omit [Fintype ι] in
@[simp] theorem pin_same (i : ι) (c : α) : (D.pin i c).p i c = 1 := by simp [pin]

omit [Fintype ι] in
theorem pin_other {i j : ι} (h : j ≠ i) (c d : α) :
    (D.pin i c).p j d = D.p j d := by simp [pin,h]

theorem restrict_mass (i : ι) (c : α) (f : ι → α) :
    (if f i = c then D.mass f else 0) = D.p i c * (D.pin i c).mass f := by
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (D.pin i c).p j (f j))
    (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, (D.pin i c).p j (f j)) =
      ∏ j ∈ univ.erase i, D.p j (f j) :=
    prod_congr rfl fun j hj => D.pin_other (mem_erase.mp hj).1 _ _
  rw [he]
  by_cases h : f i = c <;> simp [pin,h]

theorem restrict_avg (i : ι) (c : α) (g : (ι → α) → ℚ) :
    D.avg (fun f => if f i = c then g f else 0) = D.p i c * (D.pin i c).avg g := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  rw [← mul_assoc,← D.restrict_mass,mul_ite,ite_mul,mul_zero,zero_mul]

theorem marginal (i : ι) (c : α) (r : ℚ) :
    D.avg (fun f => if f i = c then r else 0) = D.p i c * r := by
  rw [D.restrict_avg i c (fun _ => r),avg_const]

def contribution (d : ι → ℚ) (c : α) (i : ι) (f : ι → α) : ℚ :=
  if f i = c then d i else 0

def load (d : ι → ℚ) (c : α) (f : ι → α) : ℚ := ∑ i, contribution d c i f

def mean (d : ι → ℚ) (c : α) : ℚ := ∑ i, D.p i c * d i

theorem avg_load (d : ι → ℚ) (c : α) :
    D.avg (load d c) = D.mean d c := by
  unfold load
  rw [D.avg_sum (contribution d c)]
  exact sum_congr rfl fun i _ => D.marginal i c (d i)

theorem avg_cross (d : ι → ℚ) (c : α) (i j : ι) :
    D.avg (fun f => contribution d c i f * contribution d c j f) =
      D.p i c * (d i * ((D.pin i c).p j c * d j)) := by
  simp only [contribution,ite_mul,zero_mul]
  rw [D.restrict_avg i c (fun f => d i * (if f j = c then d j else 0)),
    avg_scale, marginal]

theorem second_moment (d : ι → ℚ) (c : α) :
    D.avg (fun f => load d c f ^ 2) ≤ (D.mean d c)^2 + ∑ i, D.p i c * d i ^ 2 := by
  simp only [sq,load,mean,sum_mul_sum]
  rw [D.avg_sum (fun i f => ∑ j, contribution d c i f * contribution d c j f),
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [D.avg_sum (fun j f => contribution d c i f * contribution d c j f)]
  conv_rhs =>
    rhs
    rw [← Fintype.sum_ite_eq i (fun j => D.p j c * (d j * d j))]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [avg_cross]
  by_cases h : i = j
  · subst j
    rw [pin_same,ite_eq_left rfl,one_mul]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  · rw [pin_other _ (Ne.symm h),ite_eq_right h]
    exact le_of_eq (by ring)

theorem variance (d : ι → ℚ) (c : α) :
    D.avg (fun f => (load d c f - D.mean d c)^2) ≤ ∑ i, D.p i c * d i ^ 2 := by
  have he : (fun f => (load d c f - D.mean d c)^2) =
      (fun f => (load d c f ^ 2 - (2 * D.mean d c) * load d c f) - (-(D.mean d c)^2)) := by
    funext f
    ring
  rw [he,D.avg_sub _ (fun _ => - (D.mean d c)^2),avg_const,
    D.avg_sub _ (fun f => 2 * D.mean d c * load d c f),avg_scale,avg_load]
  linarith [D.second_moment d c]

/-- Indicator for a successful load test. -/
def light (d : ι → ℚ) (c : α) (w η : ℚ) (f : ι → α) : ℚ :=
  if load d c f ≤ (1-6*η)*w then 1 else 0

theorem light_bound (d : ι → ℚ) (c : α) {η w : ℚ} (hη : 0 < η) (hw : 0 < w)
    (hd : ∀ i, 0 ≤ d i)
    (hb : ∀ i, 0 < D.p i c → d i ≤ η^3*w)
    (hμ : D.mean d c ≤ (1-7*η)*w) :
    1-η ≤ D.avg (light d c w η) := by
  have hn := mul_pos hη hw
  have ht (f : ι → α) :
      (η*w)^2 * (1-light d c w η f) ≤ (load d c f - D.mean d c)^2 := by
    unfold light
    split
    · simpa using sq_nonneg (load d c f - D.mean d c)
    · rename_i h
      rw [sub_zero,mul_one]
      exact pow_le_pow_left₀ hn.le (by linarith) _
  have hs : ∑ i, D.p i c * d i ^ 2 ≤ η^3*w * D.mean d c := by
    rw [mean,mul_sum]
    apply sum_le_sum
    intro i _
    rcases (D.nonneg i c).eq_or_lt with he|hi
    · simp [← he]
    · have h := mul_le_mul_of_nonneg_left (hb i hi) (mul_nonneg hi.le (hd i))
      linarith
  have hμ' : D.mean d c ≤ w := by linarith
  have h := (D.avg_mono ht).trans ((D.variance d c).trans
    (hs.trans (mul_le_mul_of_nonneg_left hμ' (by positivity))))
  rw [avg_scale,D.avg_sub (fun _ => 1) (light d c w η),avg_const] at h
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  linarith

theorem pin_mean_le (d : ι → ℚ) (c : α) (i : ι) (hi : 0 ≤ d i) :
    (D.pin i c).mean d c ≤ d i + D.mean d c := by
  rw [mean,mean,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => D.p j c * d j)
    (mem_univ i),pin_same,one_mul,← add_assoc]
  apply add_le_add (le_add_of_nonneg_right (mul_nonneg (D.nonneg i c) hi))
  exact le_of_eq (sum_congr rfl fun j hj => by rw [D.pin_other (mem_erase.mp hj).1])

theorem survival (d : ι → ℚ) (c : α) {η w : ℚ} (hη : 0 < η) (h1 : η ≤ 1) (hw : 0 < w)
    (hd : ∀ i, 0 ≤ d i)
    (hb : ∀ i, 0 < D.p i c → d i ≤ η^3*w)
    (hμ : D.mean d c ≤ (1-8*η)*w) (i : ι) :
    D.p i c * (1-η) ≤ D.avg (fun f => if f i = c then light d c w η f else 0) := by
  rw [restrict_avg]
  rcases (D.nonneg i c).eq_or_lt with hz|hi
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hi.le
  apply (D.pin i c).light_bound d c hη hw hd
  · intro j hj
    by_cases h : j = i
    · exact h.symm ▸ hb i hi
    · rw [D.pin_other h] at hj
      exact hb j hj
  · have hc : η^3 ≤ η := by simpa using pow_le_pow_of_le_one hη.le h1 (show 1 ≤ 3 by decide)
    have h := (hb i hi).trans (mul_le_mul_of_nonneg_right hc hw.le)
    exact (D.pin_mean_le d c i (hd i)).trans (by linarith)

end Choices
end SAP.Cells
