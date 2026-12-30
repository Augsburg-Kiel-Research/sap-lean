/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxColumn

@[expose] public section

/-!
# Small rational requests

Pointwise boxing with explicit constants, followed by placement of the
equal-height boxes by interval coloring. All internal addresses are rational.
The threshold uses exactly the integer parameter from the appendix.
-/

namespace DSA.Box

open Finset

variable {ι : Type} {X : Instance ι} {p : ℕ} {h u H : ℚ} {xs : List ι}
    {gs : List (List ι)}

theorem columns (hp : 8 ≤ p) (hh : 0 < h) (m : ℕ) (hm : m ≤ 2*p)
    (hx : ∀ i ∈ xs, ∃ k, 2*p ≤ k ∧ k < 2*p+m ∧ ∃ j, Match p h k j (X.height i)) :
    ∃ out, Cover X (block p h) xs out ∧ ∀ t,
      charge X (block p h) out t ≤
      (1 + 10 / (p : ℚ)) * amount X xs t + m * slack p h 0 := by
  classical
  induction m generalizing xs with
  | zero =>
    have he : xs = [] := by
      by_contra hn
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs hn
      obtain ⟨k,hk,hk',_⟩ := hx i hi
      omega
    rw [he]
    exact ⟨[],⟨by simp,by simp⟩,by simp [charge,amount]⟩
  | succ m ih =>
    let k := 2*p+m
    let q := fun i => decide (∃ j, Match p h k j (X.height i))
    let ys := xs.filter q
    let zs := xs.filter (fun i => !q i)
    have hpart : (ys ++ zs).Perm xs := List.filter_append_perm q xs
    have hyes : ∀ i ∈ ys, ∃ j, Match p h k j (X.height i) :=
      fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have hno : ∀ i ∈ zs, ∃ r, 2*p ≤ r ∧ r < 2*p+m ∧ ∃ j, Match p h r j (X.height i) := by
      intro i hi
      obtain ⟨hi',hne⟩ := List.mem_filter.mp hi
      obtain ⟨r,hr,hr',hrm⟩ := hx i hi'
      have hne' : r ≠ k := by
        intro he
        rw [he] at hrm
        simp [q,hrm] at hne
      unfold k at hne'
      exact ⟨r,hr,by omega,hrm⟩
    obtain ⟨a,ha,ha'⟩ := column hp hh (show 2*p ≤ k by unfold k; omega)
      (by unfold k; omega) hyes
    obtain ⟨d,hd,hd'⟩ := ih (by omega) hno
    refine ⟨a ++ d,ha.join hd hpart,fun t => ?_⟩
    rw [charge_append,amount_split X hpart,Nat.cast_succ]
    linarith [ha' t,hd' t]

/-- Every label is placed inside one group of height 2 p h, and each group's
lifetime is the hull of its labels. No dependence on the number of bands. -/
theorem pointwise (hp : 8 ≤ p) (hh : 0 < h) (hx : ∀ i ∈ xs, X.height i ≤ h) :
    ∃ out, Cover X (block p h) xs out ∧ ∀ t,
      charge X (block p h) out t ≤
      (1 + 10 / (p : ℚ)) * amount X xs t + 10^13 * h * (p : ℚ)^7 := by
  have hmatch (i : ι) (hi : i ∈ xs) :
      ∃ k, 2*p ≤ k ∧ k < 2*p+2*p ∧ ∃ j, Match p h k j (X.height i) := by
    rw [show 2*p+2*p = 4*p by omega]
    exact match_exists (by omega) (X.pos i) (hx i hi)
  obtain ⟨out,hout,hload⟩ := columns hp hh _ le_rfl hmatch
  refine ⟨out,hout,fun t => (hload t).trans (add_le_add_right ?_ _)⟩
  push_cast
  exact total_slack p hh.le

theorem Cover.length_le (hc : Cover X u xs gs) : gs.length ≤ xs.length := by
  rw [← hc.perm.length_eq]
  have h := fun l hl => List.length_pos_iff.mpr (hc.packed l hl).1
  clear hc
  induction gs with
  | nil => simp
  | cons l gs ih =>
    have h₁ := h l (by simp)
    have h₂ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    rw [List.length_cons,List.flatten_cons,List.length_append]
    omega

/-- Turn the pointwise bound into one static address per input label. -/
theorem Cover.place (hc : Cover X u xs gs) (hu : 0 < u) (hh : 0 ≤ H)
    (hp : ∀ t, charge X u gs t ≤ H) : ∃ y, Inside X H xs y := by
  classical
  by_cases hn : gs = []
  · have hx : xs = [] := by simpa [hn] using hc.perm.symm
    rw [hx]
    exact ⟨fun _ => 0, by constructor <;> simp⟩
  let k := ⌊H / u⌋₊
  have hk (t : ℚ) :
      (gs.toFinset.filter fun l => (onHulls X).Active l t).card ≤ k := by
    have he : (gs.toFinset.filter fun l => (onHulls X).Active l t) =
        (gs.filter (hull X t)).toFinset := by
      ext l
      simp only [mem_filter,List.mem_toFinset,List.mem_filter]
      exact and_congr_right (fun hl => onHulls_active X (hc.packed l hl).1 t)
    rw [he]
    apply (List.toFinset_card_le _).trans
    apply Nat.le_floor
    exact (le_div_iff₀' hu).mpr (hp t)
  obtain ⟨f,hf,hs⟩ := (onHulls X).coloring gs.toFinset k hk
  have room : Room (onHulls X) k gs :=
    ⟨hn,f,fun _ hi => hf _ (List.mem_toFinset.mpr hi),
      fun _ hi _ hj => hs _ (List.mem_toFinset.mpr hi) _ (List.mem_toFinset.mpr hj)⟩
  obtain ⟨_,y,hy⟩ := room.splice hu hc.packed
  have hku : k*u ≤ H := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hh hu.le))
  exact ⟨y,⟨fun i hi => hy.bottom i (hc.perm.mem_iff.mpr hi),
    fun i hi => (hy.top i (hc.perm.mem_iff.mpr hi)).trans hku,
    fun i hi j hj => hy.sep i (hc.perm.mem_iff.mpr hi) j (hc.perm.mem_iff.mpr hj)⟩⟩

variable [Fintype ι]

theorem amount_univ (X : Instance ι) (t : ℚ) :
    amount X univ.toList t = X.load t := by
  classical
  rw [amount,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,
    Instance.load,Instance.live,Finset.sum_filter]

theorem place_small (X : Instance ι) (hp : 8 ≤ p) (hh : 0 < h) (hx : ∀ i, X.height i ≤ h) :
    ∃ y, Inside X ((1 + 10 / (p : ℚ)) * X.peak + 10^13 * h * (p : ℚ)^7) univ.toList y := by
  obtain ⟨gs,hg,hload⟩ := pointwise (xs := univ.toList) hp hh (fun i _ => hx i)
  have hc : 0 ≤ 1 + 10 / (p : ℚ) := by positivity
  have hl := X.peak_nonneg
  have hp0 : 0 < p := by omega
  apply hg.place (by unfold block; positivity) (by positivity)
  intro t
  apply (hload t).trans
  rw [amount_univ]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (X.load_le_peak t) hc) _

/-- Accuracy parameter and explicit smallness threshold. -/
def order (a : ℚ) := ⌈32 / a⌉₊
def rho (a : ℚ) := a / (2 * 10^13 * (order a : ℚ)^7)

theorem order_ge {a : ℚ} (ha : 0 < a) (h1 : a ≤ 1) : 32 ≤ order a := by
  suffices (32 : ℚ) ≤ order a by exact_mod_cast this
  apply le_trans _ (Nat.le_ceil (32 / a))
  rw [le_div_iff₀ ha]
  linarith

theorem rho_pos {a : ℚ} (ha : 0 < a) : 0 < rho a := by
  have hp : 0 < order a := Nat.ceil_pos.mpr (by positivity)
  unfold rho
  positivity

theorem power_bound {a L : ℚ} (ha : 0 < a) (h1 : a ≤ 1) (hL : 0 ≤ L) :
    (1 + 10 / (order a : ℚ)) * L +
        10^13 * (rho a * L) * (order a : ℚ)^7 ≤ (1+a) * L := by
  have hp0 : 0 < (order a : ℚ) := by
    exact_mod_cast (show 0 < order a by have := order_ge ha h1; omega)
  have hlo : (32 : ℚ) ≤ order a * a :=
    (div_le_iff₀ ha).mp (Nat.le_ceil (32 / a))
  have hmul : 10 / (order a : ℚ) ≤ a/2 := by
    rw [div_le_iff₀ hp0]
    linarith
  have he : 10^13 * (rho a * L) * (order a : ℚ)^7 = a/2 * L := by
    unfold rho
    field_simp
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hmul hL]

/-- The ceiling L can be any upper bound on the peak, including the
capacity of an individual cell of the approximation algorithm. -/
theorem small_requests (X : Instance ι) {a L : ℚ}
    (ha : 0 < a) (h1 : a ≤ 1) (hl : X.peak ≤ L)
    (hx : ∀ i, X.height i ≤ rho a * L) :
    ∃ y : ι → ℚ, X.Fits (fun i => (y i : ℝ)) (↑((1+a)*L : ℚ)) := by
  have hL : 0 ≤ L := X.peak_nonneg.trans hl
  have hH : (0 : ℝ) ≤ ↑((1+a)*L : ℚ) := by
    exact_mod_cast (show (0 : ℚ) ≤ (1+a)*L by positivity)
  cases isEmpty_or_nonempty ι with
  | inl he =>
    exact ⟨fun _ => 0, hH,fun i => isEmptyElim i,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr hn =>
    have hp : 8 ≤ order a := (show 8 ≤ 32 by omega).trans (order_ge ha h1)
    have hpos := mul_pos (rho_pos ha) (X.peak_pos.trans_le hl)
    obtain ⟨y,hy⟩ := place_small X hp hpos hx
    have hu := power_bound ha h1 hL
    have hbound := (add_le_add_left (mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 1 + 10 / (order a : ℚ) by positivity)) _).trans hu
    have hm (i : ι) : i ∈ (univ : Finset ι).toList := by simp
    refine ⟨y, hH, fun i => ?_, fun i => ?_, fun i j hij hmeet => ?_⟩
    · exact_mod_cast hy.bottom i (hm i)
    · exact_mod_cast (hy.top i (hm i)).trans hbound
    · rcases hy.sep i (hm i) j (hm j) hij hmeet with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h

end DSA.Box
