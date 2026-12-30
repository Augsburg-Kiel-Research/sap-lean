/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Division

@[expose] public section

/-! For every dyadic band [L,2L), use n equal source intervals. In the
contracted target band place n+1 cells. The extra cell collects tasks
whose bottom lies too close to the outer edge for their height scale. -/
namespace SAP.Tiny.Grid
variable (G : Grid)
abbrev Cell := ℤ × Fin (G.n+1)
def ratio := (1-3*G.γ)/(1+G.γ)
def step (k : ℤ) := G.γ * pow2 k
def width (k : ℤ) := G.ratio * G.step k
def left (c : G.Cell) := (1-3*G.γ)*pow2 c.1 + c.2.val*G.width c.1
def right (c : G.Cell) := G.left c + G.width c.1

def source (c : G.Cell) :=
  if c.2.val = G.n then 0 else pow2 c.1 + c.2.val*G.step c.1

theorem ratio_low : 1/2 ≤ G.ratio := by
  rw [ratio,le_div_iff₀ (by linarith [G.pos])]
  linarith [G.small]

theorem ratio_high : G.ratio ≤ 1-3*G.γ := by
  rw [ratio,div_le_iff₀ (by linarith [G.pos])]
  linarith [mul_nonneg (show 0 ≤ 1-3*G.γ by linarith [G.small]) G.pos.le]

theorem load_ratio : (1-4*G.γ)*(1+G.γ^2) ≤ G.ratio := by
  rw [ratio,le_div_iff₀ (by linarith [G.pos])]
  linarith [sq_nonneg G.γ,pow_pos G.pos 3,pow_pos G.pos 4]

theorem step_pos (k : ℤ) : 0 < G.step k := mul_pos G.pos (positive k)

theorem width_pos (k : ℤ) : 0 < G.width k :=
  mul_pos (by linarith [G.ratio_low]) (G.step_pos _)

theorem full (k : ℤ) : (G.n:ℚ)*G.step k = pow2 k := by
  rw [step,←mul_assoc,G.unit,one_mul]

theorem total (k : ℤ) : ((G.n:ℚ)+1)*G.width k = (1-3*G.γ)*pow2 k := by
  have hr : G.ratio * (1+G.γ) = 1-3*G.γ :=
    div_mul_cancel₀ _ (by linarith [G.pos])
  unfold width
  rw [mul_left_comm,add_mul,full,one_mul,step]
  linarith only [congrArg (· * pow2 k) hr]

theorem band (c : G.Cell) :
    (1-3*G.γ)*pow2 c.1 ≤ G.left c ∧ G.right c ≤ (1-3*G.γ)*pow2 (c.1+1) := by
  have hj : (c.2.val:ℚ) ≤ G.n := by exact_mod_cast Nat.lt_succ_iff.mp c.2.isLt
  unfold right left
  rw [succ]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (G.width_pos _).le)
  · linarith only [G.total c.1,mul_le_mul_of_nonneg_right hj (G.width_pos c.1).le]

theorem order (c d : G.Cell) (h : c.1 < d.1 ∨ c.1 = d.1 ∧ c.2 < d.2) :
    G.right c ≤ G.left d := by
  rcases h with h | ⟨eq,h⟩
  · exact (G.band c).2.trans <| le_trans (mul_le_mul_of_nonneg_left
      (mono.monotone (show c.1+1 ≤ d.1 by omega)) (by linarith [G.small])) (G.band d).1
  · unfold right left
    rw [eq]
    have hj : (c.2.val:ℚ)+1 ≤ d.2.val := by exact_mod_cast (show c.2.val+1 ≤ d.2.val from h)
    linarith only [mul_le_mul_of_nonneg_right hj (G.width_pos d.1).le]

theorem apart (c d : G.Cell) (ne : c ≠ d) :
    G.right c ≤ G.left d ∨ G.right d ≤ G.left c := by
  rcases lt_trichotomy c.1 d.1 with h|h|h
  · exact .inl (G.order c d (.inl h))
  · rcases lt_or_gt_of_ne (show c.2 ≠ d.2 from fun e => ne (Prod.ext h e)) with k|k
    · exact .inl (G.order c d (.inr ⟨h,k⟩))
    · exact .inr (G.order d c (.inr ⟨h.symm,k⟩))
  · exact .inr (G.order d c (.inl h))

theorem ordinary (c : G.Cell) (h : c.2.val ≠ G.n) :
    G.right c ≤ (1-2*G.γ)*G.source c := by
  have hw : G.width c.1 ≤ (1-3*G.γ)*G.step c.1 :=
    mul_le_mul_of_nonneg_right G.ratio_high (G.step_pos c.1).le
  have hw' : G.width c.1 ≤ G.γ * pow2 c.1 :=
    hw.trans (mul_le_of_le_one_left (G.step_pos c.1).le (by linarith [G.pos]))
  have h' : G.width c.1 ≤ (1-2*G.γ)*G.step c.1 :=
    hw.trans (mul_le_mul_of_nonneg_right (by linarith [G.pos]) (G.step_pos c.1).le)
  rw [right,left,source,ite_eq_right h]
  linarith only [hw',mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℚ) c.2.val)]

end SAP.Tiny.Grid
