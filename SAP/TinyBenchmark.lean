/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyPalette

@[expose] public section

/-! A common sequence of divisions works for every group and subinterval.
The selected tasks of a group meet one of its marks and avoid every
smaller mark. This identifies their recursive subproblems. -/
namespace SAP.Tiny
open Finset Cells Quantitative.Cutoff
variable {ι : Type} (P : Classes ι) (a : ℕ) (g : ℤ)

def tasks := (kept P a).filter (fun i => group a (level (P.room i)) = g)
def mark (j : ι) := group a (level (P.residual j))

variable {a g P} {i j : ι} {y : ι → ℝ}

theorem order {s t : ℚ} (hs : 0 < s) (h : s ≤ t) : level s ≤ level t := by
  by_contra! h'
  have hu := mono.monotone (show level t + 1 ≤ level s by omega)
  rw [succ] at hu
  exact (bracket (hs.trans_le h)).2.not_ge ((hu.trans (bracket hs).1).trans h)

theorem group_mono (a : ℕ) : Monotone (group a) := by
  intro k l h
  have h₁ : k / 306 ≤ l / 306 := by omega
  exact Int.ediv_le_ediv (by exact_mod_cast shifts_pos) (by omega)

theorem active (hy : P.X.Fits P.s y) (hi : i ∈ tasks P a g) :
    (∃ j ∈ P.marks i, mark P a j = g) ∧
      ∀ j ∈ P.marks i, 0 < P.residual j ∧ g ≤ mark P a j := by
  obtain ⟨hk,he⟩ := mem_filter.mp hi
  have hn := (mem_filter.mp (mem_filter.mp hk).1).1
  obtain ⟨j,hj,h⟩ := P.witness hn
  refine ⟨⟨j,hj,by rwa [mark,h]⟩,?_⟩
  intro l hl
  have hs := (P.X.pos i).trans_le (Classes.room_bounds hy hn).1
  have hm : P.room i ≤ P.residual l := by
    rw [Classes.room,dite_eq_left (show (P.marks i).Nonempty from ⟨j,hj⟩)]
    exact inf'_le _ hl
  exact ⟨hs.trans_le hm,he ▸ group_mono a (order hs hm)⟩

theorem one_group_at [Fintype ι] [DecidableEq ι] (hy : P.X.Fits P.s y)
    (hr : 2*P.r < P.X.capacity) (ht : P.τ ≤ 1/2^2000)
    (ha : a ∈ range n) {z : ι → Choice} (hz : Divided P z y) (g : ℤ)
    (t : Finset ι) (hs : t ⊆ tasks P a g) :
    ∃ x : ι → palette P.r a g → ℚ,
      Fractional P.X (fun d : palette P.r a g => width d) η x ∧
      fractionalValue P.X x = mass * P.X.value t ∧
      ∀ i d, 0 < x i d → i ∈ t ∧ UsesAt P.τ P.X y P.room i d ∧ FitsPath P z i d := by
  have sub (i) (hi : i ∈ t) : i ∈ P.S :=
    (mem_filter.mp (mem_filter.mp (hs hi)).1).1
  have st : t ⊆ P.s := by
    intro i hi
    have hn := (mem_filter.mp (sub i hi)).1
    exact (Classes.mem_rest (mem_filter.mp (mem_filter.mp hn).1).1).1
  apply assign_at ht (hy.restrict st) (fun d : palette P.r a g => d.val)
    (fun i d => FitsPath P z i d.val)
  intro i hi
  obtain ⟨p,hp,hf⟩ := place_at hy hr hz (sub i hi)
  obtain ⟨hk,he⟩ := mem_filter.mp (hs hi)
  have hl := listed (p := p) ha hp.pos (mem_filter.mp hk).2 hp.located hf.1
  rw [he] at hl
  exact ⟨⟨p,hl⟩,hp,hf⟩

theorem one_group [Fintype ι] [DecidableEq ι] (hy : P.X.Fits P.s y)
    (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ)
    (ha : a ∈ range n) {z : ι → Choice} (hz : Divided P z y) (g : ℤ)
    (t : Finset ι) (hs : t ⊆ tasks P a g) :
    ∃ x : ι → palette P.r a g → ℚ,
      Fractional P.X (fun d : palette P.r a g => width d) η x ∧
      fractionalValue P.X x = mass * P.X.value t ∧
      ∀ i d, 0 < x i d → i ∈ t ∧ Uses P.X y P.room i d ∧ FitsPath P z i d := by
  have h := one_group_at hy hr (ht.trans_le sigma_bound) ha hz g t hs
  rw [ht] at h
  exact h

theorem benchmark [Fintype ι] [DecidableEq ι] (hy : P.X.Fits P.s y)
    (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ) :
    ∃ a ∈ range n, ∃ z, Divided P z y ∧
      (1-e)*P.X.value P.S ≤ P.X.value (kept P a) ∧
      ∀ g t, t ⊆ tasks P a g →
        ∃ x : ι → palette P.r a g → ℚ,
          Fractional P.X (fun d : palette P.r a g => width d) η x ∧
          fractionalValue P.X x = mass * P.X.value t ∧
          ∀ i d, 0 < x i d → i ∈ t ∧ Uses P.X y P.room i d ∧ FitsPath P z i d := by
  obtain ⟨a,ha,hk⟩ := shift P
  obtain ⟨z,hz⟩ := divide hy
  exact ⟨a,ha,z,hz,hk,one_group hy hr ht ha hz⟩

end SAP.Tiny
