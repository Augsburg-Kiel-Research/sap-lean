/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsCoins

@[expose] public section

/-!
# Deterministic play in the cell game

A leaf carries the entire score including all earned profits and the
failure adjustment. At decision nodes the policy maximizes the ordinary
continuation value. At a chance node it chooses a positive probability
outcome maximizing the value minus the updated penalty. Products for
individual cell and slot pairs occur only on this selected path.
-/

namespace SAP.Cells
open Finset Coin

inductive Game (β α : Type) where
  | leaf (result : α) (score : ℚ)
  | choose (left right : Game β α)
  | toss (z : ℚ) (active : Finset β) (up down : Game β α)

namespace Game
variable {β α : Type}

def value : Game β α → ℚ
  | .leaf _ v => v
  | .choose l r => max l.value r.value
  | .toss z _ u d => prob z true * u.value + prob z false * d.value

variable [Fintype β] [DecidableEq β] (η cost : ℚ)

def advance (M : β → ℚ) (z : ℚ) (s : Finset β) (b : Bool) (k : β) :=
  if k ∈ s then M k * factor η z b else M k

def adjusted (M : β → ℚ) (g : Game β α) := g.value - cost * ∑ k, M k

def takeUp (M : β → ℚ) (z : ℚ) (s : Finset β) (u d : Game β α) :=
  decide (0 < prob z true ∧
    adjusted cost (advance η M z s false) d ≤ adjusted cost (advance η M z s true) u)

def run : Game β α → (β → ℚ) → α × ℚ
  | .leaf x v, _ => (x,v)
  | .choose l r, M =>
    if r.value ≤ l.value then run l M else run r M
  | .toss z s u d, M =>
    if takeUp η cost M z s u d then run u (advance η M z s true)
    else run d (advance η M z s false)

variable {η cost}

omit [Fintype β] in
theorem advance_mean (hη : 0 < η) (M : β → ℚ) (z : ℚ) (s : Finset β) (k : β) :
    prob z true * advance η M z s true k + prob z false * advance η M z s false k = M k := by
  by_cases hk : k ∈ s
  · simp only [advance,ite_eq_left hk]
    have h := mean_factor hη z
    unfold mean at h
    linarith [congrArg (fun r => M k * r) h]
  · simp only [advance,ite_eq_right hk,← add_mul,prob_total,one_mul]

theorem adjusted_mean (hη : 0 < η) (M : β → ℚ) (z : ℚ) (s : Finset β) (u d : Game β α) :
    prob z true * adjusted cost (advance η M z s true) u +
      prob z false * adjusted cost (advance η M z s false) d =
        adjusted cost M (.toss z s u d) := by
  have he := sum_congr (s₁ := univ) rfl fun k _ => advance_mean hη M z s k
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  simp only [adjusted,value]
  rw [← he]
  ring

theorem selected_branch (hη : 0 < η) (M : β → ℚ) {z : ℚ} (hz : 0 ≤ z)
    (s : Finset β) (u d : Game β α) :
    let b := takeUp η cost M z s u d
    0 < prob z b ∧ adjusted cost M (.toss z s u d) ≤
      adjusted cost (advance η M z s b) (if b then u else d) := by
  let a := adjusted cost (advance η M z s true) u
  let c := adjusted cost (advance η M z s false) d
  have ht := prob_nonneg hz true
  have hf : 0 < prob z false := sub_pos.mpr (frac_lt z)
  have he := prob_total z
  dsimp only [takeUp]
  rw [← adjusted_mean hη]
  by_cases hb : 0 < prob z true ∧ c ≤ a
  · rw [decide_eq_true hb,ite_eq_left rfl]
    refine ⟨hb.1,?_⟩
    change prob z true * a + prob z false * c ≤ a
    linarith [mul_le_mul_of_nonneg_left hb.2 hf.le,congrArg (fun r => r*a) he]
  · rw [decide_eq_false hb]
    refine ⟨hf,?_⟩
    change prob z true * a + prob z false * c ≤ c
    rcases ht.eq_or_lt with hz'|ht'
    · simp [← hz'] at he ⊢
      rw [he,one_mul]
    · have hca := le_of_not_ge (fun h => hb ⟨ht',h⟩)
      linarith [mul_le_mul_of_nonneg_left hca ht,congrArg (fun r => r*c) he]

/-- Every path in the tree obeys the token bound unless the play fails.
A completed play with all true loads below their limit is a valid result. -/
inductive Valid (η L R U : ℚ) (ok : α → Prop) :
    (β → ℚ) → (β → ℕ) → Game β α → Prop where
  | leaf {T K x v} (h : v ≤ R ∨ (v ≤ R+U ∧
      (∀ k, (K k : ℚ) ≤ (1-4*η)*L) ∧ ((∀ k, T k ≤ (1-2*η)*L) → ok x))) :
      Valid η L R U ok T K (.leaf x v)
  | choose {T K l r} (hl : Valid η L R U ok T K l) (hr : Valid η L R U ok T K r) :
      Valid η L R U ok T K (.choose l r)
  | toss {T K u d z s} (hz : 0 ≤ z)
      (h : ∀ b : Bool, 0 < prob z b → Valid η L R U ok
        (fun k => if k ∈ s then T k + z else T k)
        (fun k => if k ∈ s then K k + tokens z b else K k)
        (if b then u else d)) : Valid η L R U ok T K (.toss z s u d)

def Certificate (η : ℚ) (T : β → ℚ) (K : β → ℕ) (M : β → ℚ) : Prop :=
  ∀ k, 0 < M k ∧ (η:ℝ)*(1-η)*T k - η*K k ≤ Real.log (M k)

omit [Fintype β] in
theorem Certificate.step {T : β → ℚ} {K : β → ℕ} {M : β → ℚ}
    (hm : Certificate η T K M) (hη : 0 < η) {z : ℚ} (hz : 0 ≤ z)
    (s : Finset β) (b : Bool) : Certificate η
      (fun k => if k ∈ s then T k + z else T k)
      (fun k => if k ∈ s then K k + tokens z b else K k) (advance η M z s b) := by
  intro k
  by_cases hk : k ∈ s
  · simp only [advance,ite_eq_left hk]
    obtain ⟨hp,hl⟩ := hm k
    have hf := factor_pos hη z b
    refine ⟨mul_pos hp hf,?_⟩
    push_cast
    rw [Real.log_mul (by exact_mod_cast hp.ne') (by exact_mod_cast hf.ne')]
    linarith [log_factor hη hz b]
  · simpa only [advance,ite_eq_right hk] using hm k

variable {L R U : ℚ} {ok : α → Prop} {T : β → ℚ} {K : β → ℕ} {M : β → ℚ}

omit [Fintype β] [DecidableEq β] in
theorem Certificate.overloaded (hm : Certificate η T K M)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L) (k : β)
    (hc : (K k : ℚ) ≤ (1-4*η)*L) (ho : (1-2*η)*L ≤ T k) :
    Real.exp ((η:ℝ)^2*L) ≤ (M k : ℝ) := by
  have he : (0 : ℝ) < η := by exact_mod_cast hη
  have he' : (η : ℝ) ≤ 1 := by exact_mod_cast (show η ≤ 1 by linarith)
  have hl : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hc' : (K k : ℝ) ≤ (1-4*(η:ℝ))*L := by exact_mod_cast hc
  have ho' : (1-2*(η:ℝ))*L ≤ T k := by exact_mod_cast ho
  have he'' : 0 ≤ (η:ℝ)*(1-η) := mul_nonneg he.le (by linarith)
  apply (Real.le_log_iff_exp_le (by exact_mod_cast (hm k).1 : (0:ℝ) < M k)).mp
  linarith [(hm k).2,mul_le_mul_of_nonneg_left hc' he.le,
    mul_le_mul_of_nonneg_left ho' he'',mul_nonneg (pow_pos he 3).le hl]

/-- At the end an invalid packing is replaced by the best path alone. -/
def returned (ok : α → Prop) [DecidablePred ok] (R : ℚ) (p : α × ℚ) :=
  if ok p.1 then max R p.2 else R

omit [DecidableEq β] in
theorem leaf_bound [DecidablePred ok] (hm : Certificate η T K M)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (hp : 0 ≤ cost) (hu : (U:ℝ) ≤ cost * Real.exp ((η:ℝ)^2*L))
    {x : α} {v : ℚ} (h : v ≤ R ∨ (v ≤ R+U ∧
      (∀ k, (K k : ℚ) ≤ (1-4*η)*L) ∧ ((∀ k, T k ≤ (1-2*η)*L) → ok x))) :
    adjusted cost M (.leaf x v) ≤ returned ok R (x,v) := by
  have hn := mul_nonneg hp (sum_nonneg (s := univ) (f := M) fun k _ => (hm k).1.le)
  simp only [adjusted,value,returned]
  split
  · exact (sub_le_self v hn).trans (le_max_right _ _)
  · rename_i hbad
    rcases h with hv|⟨hv,hk,hx⟩
    · exact (sub_le_self v hn).trans hv
    · obtain ⟨k,ht⟩ := not_forall.mp (mt hx hbad)
      have hot := hm.overloaded hη h1 hL k (hk k) (le_of_not_ge ht)
      have hcost : U ≤ cost * M k := by
        exact_mod_cast hu.trans (mul_le_mul_of_nonneg_left hot (by exact_mod_cast hp))
      have hsum : M k ≤ ∑ j, M j := single_le_sum (fun j _ => (hm j).1.le) (mem_univ k)
      linarith [mul_le_mul_of_nonneg_left hsum hp]

theorem Valid.bound [DecidablePred ok] {g : Game β α} (hg : Valid η L R U ok T K g)
    (hm : Certificate η T K M) (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L)
    (hp : 0 ≤ cost) (hu : (U:ℝ) ≤ cost * Real.exp ((η:ℝ)^2*L)) :
    adjusted cost M g ≤ returned ok R (run η cost g M) := by
  induction hg generalizing M with
  | leaf h => exact leaf_bound hm hη h1 hL hp hu h
  | @choose T K l r _ _ il ir =>
    rw [run]
    split
    · rename_i h
      simpa only [adjusted,value,max_eq_left h] using il hm
    · rename_i h
      simpa only [adjusted,value,max_eq_right (le_of_not_ge h)] using ir hm
  | @toss T K u d z s hz _ ih =>
    obtain ⟨hpos,hstep⟩ := selected_branch (cost := cost) hη M hz s u d
    have result := hstep.trans (ih _ hpos (hm.step hη hz s _))
    rw [run]
    cases h : takeUp η cost M z s u d <;> simpa only [h,ite_true,ite_false,
      Bool.false_eq_true] using result

theorem Valid.initial [DecidablePred ok] {g : Game β α}
    (hg : Valid η L R U ok (fun _ => 0) (fun _ => 0) g)
    (hη : 0 < η) (h1 : η ≤ 1/32) (hL : 0 ≤ L) (hp : 0 ≤ cost)
    (hu : (U:ℝ) ≤ cost * Real.exp ((η:ℝ)^2*L)) :
    g.value - cost * Fintype.card β ≤ returned ok R (run η cost g (fun _ => 1)) := by
  have hm : Certificate η (fun _ : β => 0) (fun _ => 0) (fun _ => 1) := by
    intro k
    simp
  simpa [adjusted] using hg.bound hm hη h1 hL hp hu

end Game
end SAP.Cells
