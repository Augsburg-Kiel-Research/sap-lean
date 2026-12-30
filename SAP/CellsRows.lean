/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPlanner
public import SAP.CellsGame

@[expose] public section

/-!
# Binary size of continuation values and correctness of the tabulated policy

An input common denominator D need only cover the individual rewards
and coin probabilities. The denominator of a continuation with n
remaining rounds divides D^(n+1). This avoids any dependence on the
number of paths through the decision tree.
-/

namespace SAP.Cells.Planner
open Coin Game

variable {σ β α : Type} [DecidableEq σ]

structure Bounded (D B : ℕ) (q : ℚ) : Prop where
  den : q.den ∣ D
  mag : |q| ≤ B

def Menu.costs (D A : ℕ) : Menu σ β α → Prop
  | .one a => 0 ≤ a.z ∧ Bounded D A a.reward ∧ ∀ b, (prob a.z b).den ∣ D
  | .fork l h => l.costs D A ∧ h.costs D A

variable {D A E B : ℕ} {u v z : ℚ}

theorem Bounded.coin (hu : Bounded E B u) (hv : Bounded E B v)
    (hz : 0 ≤ z) (hp : ∀ b, (prob z b).den ∣ D) :
    Bounded (D*E) B (prob z true * u + prob z false * v) := by
  constructor
  · exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd
      ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (hp _) hu.den))
      ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (hp _) hv.den)))
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (prob_nonneg hz true),abs_of_nonneg (prob_nonneg hz false)]
    apply (add_le_add (mul_le_mul_of_nonneg_left hu.mag (prob_nonneg hz true))
      (mul_le_mul_of_nonneg_left hv.mag (prob_nonneg hz false))).trans
    rw [← add_mul,prob_total,one_mul]

theorem Bounded.step (hr : Bounded D A z) (hu : Bounded (D*E) B u) :
    Bounded (D*E) (A+B) (z+u) := by
  constructor
  · exact (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (hr.den.trans (Nat.dvd_mul_right _ _)) hu.den)
  · rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add hr.mag hu.mag)

theorem bounded_price {r : Row σ} (h : ∀ s, Bounded E B (read r s))
    {m : Menu σ β α} (hm : m.costs D A) : Bounded (D*E) (A+B) (price r m) := by
  induction m with
  | one a =>
    obtain ⟨hz,hr,hp⟩ := hm
    exact hr.step ((h _).coin (h _) hz hp)
  | fork l h il ih =>
    rw [price]
    rcases le_total (price r l) (price r h) with he|he
    · rw [max_eq_right he]; exact ih hm.2
    · rw [max_eq_left he]; exact il hm.1

variable {terminal : σ → ℚ} {states : List σ} {ms : List (Stage σ β α)}

theorem bounded_head (hs : ∀ s, s ∈ states) (ht : ∀ s, Bounded D A (terminal s))
    (hm : ∀ m ∈ ms, ∀ s, (m s).costs D A) (s : σ) :
    Bounded (D^(ms.length+1)) ((ms.length+1)*A)
      (read ((build terminal states ms).headD []) s) := by
  induction ms generalizing s with
  | nil => simpa [build,read_table (hs s)] using ht s
  | cons m rest ih =>
    have hv := bounded_price (ih (fun l hl => hm l (List.mem_cons_of_mem _ hl)))
      (hm m List.mem_cons_self s)
    simp only [build,List.headD_cons,read_table (hs s),List.length_cons]
    rw [pow_succ',Nat.add_mul,one_mul,Nat.add_comm (_*A)]
    exact hv

theorem bounded_entry (hs : ∀ s, s ∈ states) (ht : ∀ s, Bounded D A (terminal s))
    (hm : ∀ m ∈ ms, ∀ s, (m s).costs D A)
    {r : Row σ} (hr : r ∈ build terminal states ms) (s : σ) :
    ∃ n ≤ ms.length, Bounded (D^(n+1)) ((n+1)*A) (read r s) := by
  induction ms with
  | nil =>
    simp [build] at hr
    exact ⟨0,le_rfl,by simpa [hr,read_table (hs s)] using ht s⟩
  | cons m rest ih =>
    rw [build] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,le_refl _,bounded_head hs ht hm s⟩
    · obtain ⟨n,hn,h⟩ := ih (fun l hl => hm l (List.mem_cons_of_mem _ hl)) hr
      exact ⟨n,hn.trans (Nat.le_succ _),h⟩

theorem Bounded.bits {q : ℚ} {n b : ℕ} (h : Bounded (D^(n+1)) ((n+1)*A) q)
    (hd : 0 < D) (hd' : D ≤ 2^b) (ha : A ≤ 2^b) :
    q.den ≤ 2^(b*(n+1)) ∧ q.num.natAbs < 2^((b+1)*(n+1)+b) := by
  have he : q.den ≤ 2^(b*(n+1)) := by
    rw [pow_mul]
    exact (Nat.le_of_dvd (by positivity) h.den).trans (Nat.pow_le_pow_left hd' _)
  have hc : q.num.natAbs ≤ (n+1)*A*q.den := by
    suffices (q.num.natAbs:ℚ) ≤ (((n+1)*A*q.den:ℕ):ℚ) by exact_mod_cast this
    rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q.den),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h.mag (by positivity)
  refine ⟨he,hc.trans_lt ?_⟩
  rw [show (b+1)*(n+1)+b = (n+1)+b+b*(n+1) by ring,pow_add,pow_add]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) he).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self
      (by positivity)) (by positivity))

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  {η L U R W : ℚ} {active : β → Finset ι} {zs : ι → ℚ} {score : (ι → Bool) → ℚ}
  {ok : α → Prop} [DecidablePred ok] {s : σ} {x : α}

/-- The executed algorithm uses the rows and a single forward pass.
The assumptions about validity and the comparison refer to its tree semantics. -/
theorem plan_guarantee {P d N : ℕ} {R₀ : ℚ} (hst : ∀ t, t ∈ states)
    (valid : Valid η L R U ok (fun _ => 0) (fun _ => 0) (game terminal ms s x 0))
    (play : Replay zs Finset.univ (game terminal ms s x 0) score)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (hP : 2 ≤ P) (hN : (N:ℚ) ≤ η*P) (hd : P ≤ 2^d) (hdL : (16:ℚ)*d ≤ η^2*L)
    (hw : 0 ≤ W) (hu : 0 ≤ U) (hu' : U ≤ N*W)
    (hn : Fintype.card β ≤ N^2)
    (hz : ∀ i, 0 ≤ zs i) (hs : ∀ k, ∑ i ∈ active k, zs i ≤ (1-6*η)*L)
    (hf : ∀ f, R₀+(1-9*η)*W - 2*U ≤ score f)
    (hsucc : ∀ f, (∀ k, (count (active k) zs f : ℚ) ≤ (1-5*η)*L) →
      R₀+(1-9*η)*W ≤ score f) :
    R₀+(1-11*η)*W ≤ returned ok R (plan η (U/P^4) terminal states ms s x 0 (fun _ => 1)) := by
  rw [plan_eq _ _ _ _ hst]
  exact guarantee valid play hη h1 hL hP hN hd hdL hw hu hu' hn hz hs hf hsucc

end SAP.Cells.Planner
