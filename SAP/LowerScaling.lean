/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerSlots

@[expose] public section

/-!
# Integer scaling for the storage gadget

All widths, including partial sums defining guard sizes, have a common
denominator. All task profits have a separate, constant denominator.
-/

namespace SAP.Lower

def OnGrid (c : ℕ) (x : ℚ) : Prop := ∃ i : ℕ, c*x = i

namespace OnGrid

variable {c : ℕ} {x y : ℚ}

theorem nat (c m : ℕ) : OnGrid c m := ⟨c*m,by push_cast; rfl⟩

theorem add (hx : OnGrid c x) (hy : OnGrid c y) : OnGrid c (x+y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,by rw [mul_add,hi,hj,Nat.cast_add]⟩

theorem sub (hx : OnGrid c x) (hy : OnGrid c y) (hle : y ≤ x) : OnGrid c (x-y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hji : j ≤ i := Nat.cast_le (α := ℚ) |>.mp
    (hj ▸ hi ▸ mul_le_mul_of_nonneg_left hle (show (0 : ℚ) ≤ c by positivity))
  exact ⟨i-j,by rw [mul_sub,hi,hj,Nat.cast_sub hji]⟩

theorem mul (hx : OnGrid c x) (n : ℕ) : OnGrid c (n*x) := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨n*i,by rw [mul_left_comm,hi,Nat.cast_mul]⟩

theorem sum {ι : Type} (s : Finset ι) {w : ι → ℚ} (h : ∀ i ∈ s, OnGrid c (w i)) :
    OnGrid c (s.sum w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end OnGrid

def heightScale (n : ℕ) : ℕ := 10000*n^4
def capacity (n : ℕ) (cells : Finset ℕ) : ℚ := 2*(100*(n : ℚ)^2)+gapWidth n cells

variable {n : ℕ}

theorem scaled_steps (hn : 0 < n) :
    heightScale n * delta n = 100*(n : ℚ)^2 ∧
    heightScale n * zeta n = 10*(n : ℚ) ∧ heightScale n * divider n = 1 := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  unfold heightScale divider zeta delta
  push_cast
  constructor
  · field_simp; norm_num
  constructor <;> field_simp <;> norm_num

theorem grid_steps (hn : 0 < n) :
    OnGrid (heightScale n) (delta n) ∧ OnGrid (heightScale n) (zeta n) ∧
    OnGrid (heightScale n) (divider n) := by
  obtain ⟨hd,hz,he⟩ := scaled_steps hn
  exact ⟨⟨100*n^2,by push_cast; exact hd⟩,⟨10*n,by push_cast; exact hz⟩,
    ⟨1,by push_cast; exact he⟩⟩

theorem grid_initial (hn : 0 < n) (i : ℕ) : OnGrid (heightScale n) (initial n i) :=
  (show OnGrid (heightScale n) 1 from ⟨heightScale n, mul_one _⟩).add ((grid_steps hn).1.mul i)

theorem grid_reward (hn : 0 < n) (k : ℕ) : OnGrid (heightScale n) (payHeight n k) := by
  unfold payHeight base
  have hb := (grid_steps hn).1.mul (2*n)
  push_cast at hb
  exact ((show OnGrid (heightScale n) 1 from ⟨heightScale n,mul_one _⟩).add hb).add
    ((grid_steps hn).2.1.mul k)

theorem replacement_pos {rank : ℕ → ℕ} {i : ℕ} (hn : 0 < n) (hr : rank i ≤ n) :
    0 < replacement n rank i := by
  obtain ⟨_,_,_,_,hp,he⟩ := widths hn
  have hu := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ n by exact_mod_cast hn)
    (show 0 ≤ (n : ℚ)*delta n by positivity)
  linarith [replacement_shortfall hn hr]

theorem grid_replacement {rank : ℕ → ℕ} {i : ℕ} (hn : 0 < n) (hr : rank i ≤ n) :
    OnGrid (heightScale n) (replacement n rank i) := by
  have hg := (grid_initial hn i).mul 2
  push_cast at hg
  exact hg.sub (grid_reward hn _) (sub_pos.mp (replacement_pos hn hr)).le

/-- All prefix and suffix widths used for the guards are on the same grid. -/
theorem grid_width (hn : 0 < n) (cells : Finset ℕ) :
    OnGrid (heightScale n) (gapWidth n cells) := by
  have hg := (OnGrid.sum cells (fun i _ => grid_initial hn i)).mul 2
  push_cast at hg
  exact hg.add ((grid_steps hn).2.2.mul (cells.card-1))

theorem grid_capacity (hn : 0 < n) (cells : Finset ℕ) :
    OnGrid (heightScale n) (capacity n cells) := by
  have hg := OnGrid.nat (heightScale n) (2*(100*n^2))
  push_cast at hg
  exact hg.add (grid_width hn cells)

theorem capacity_bound {cells : Finset ℕ} (hn : 0 < n) (hs : cells.card = n)
    (hi : ∀ i ∈ cells, i ≤ n) :
    (heightScale n : ℚ)*capacity n cells ≤ ↑(2030000*n^6 : ℕ) := by
  have hw := (gap_width_bound hn hs.le hi).2
  rw [hs] at hw
  obtain ⟨_,he,hz,hz',hd,hd'⟩ := widths hn
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hu := mul_le_mul_of_nonneg_right hn' hz.le
  have hu' := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ (n : ℚ)^2 by nlinarith) hd.le
  have hc : capacity n cells ≤ 203*(n : ℚ)^2 := by
    unfold capacity
    nlinarith [mul_le_mul_of_nonneg_left hn' (show (0 : ℚ) ≤ n by positivity)]
  have he' := mul_le_mul_of_nonneg_left hc (show (0 : ℚ) ≤ heightScale n by positivity)
  refine he'.trans (le_of_eq ?_)
  unfold heightScale
  push_cast
  ring

def profitScale : ℕ := 2800000

theorem grid_profits (n D : ℕ) :
    OnGrid profitScale (u*n) ∧ OnGrid profitScale (u*n+3) ∧ OnGrid profitScale (v*n) ∧
    OnGrid profitScale ((D : ℚ)-1+slope*D/2) ∧ OnGrid profitScale (-1+slope*D/2)
      ↔ 4 ≤ D := by
  constructor
  · rintro ⟨_,_,_,_,⟨j,hj⟩⟩
    have hj' : (0 : ℚ) ≤ j := by positivity
    unfold profitScale slope at hj
    push_cast at hj
    by_contra! h
    have hd : (D : ℚ) ≤ 3 := by exact_mod_cast (show D ≤ 3 by omega)
    linarith
  · intro h
    have hu : OnGrid profitScale (u*n) := by
      rw [mul_comm]
      exact OnGrid.mul ⟨1038453,by rw [constants.2.1]; norm_num [profitScale]⟩ n
    have hv : OnGrid profitScale (v*n) := by
      rw [mul_comm]
      exact OnGrid.mul ⟨938453,by rw [constants.2.2.1]; norm_num [profitScale]⟩ n
    have he : OnGrid profitScale (-1+slope*D/2) := by
      refine ⟨878220*D-2800000,?_⟩
      rw [Nat.cast_sub (by omega)]
      unfold slope profitScale
      push_cast
      ring
    refine ⟨hu,hu.add ⟨8400000,by norm_num [profitScale]⟩,hv,?_,he⟩
    rw [show (D : ℚ)-1+slope*D/2 = D+(-1+slope*D/2) by ring]
    exact (OnGrid.nat _ _).add he

theorem positive_profits (hn : 0 < n) {D : ℕ} (hd : 4 ≤ D) :
    0 < u*n ∧ 0 < v*n ∧ 0 < (D : ℚ)-1+slope*D/2 ∧ 0 < -1+slope*D/2 := by
  have h : (4 : ℚ) ≤ D := by exact_mod_cast hd
  rw [constants.2.1,constants.2.2.1]
  unfold slope
  exact ⟨by positivity,by positivity,by linarith,by linarith⟩

end SAP.Lower
