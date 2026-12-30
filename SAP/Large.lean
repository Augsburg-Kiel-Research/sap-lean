/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Positions

@[expose] public section

/-! Exact optimization of the explicit tasks. For a fixed lower bound on
relative height the number of placement trials is polynomial in the
number of input tasks, independently of the numerical input precision. -/
namespace SAP.Explicit
variable {ι : Type} [DecidableEq ι] (X : Instance ι) (q : ℕ)

def big (i : ι) (_ : ℚ) : Bool := decide (X.capacity ≤ q * X.height i)

def heights (ids : List ι) := (ids.filter (fun i => big X q i 0)).map X.height

def positions (ids : List ι) := grid [0] (heights X q ids) q

def large (ids : List ι) := run X (positions X q ids) (big X q) ids

theorem large_valid (ids : List ι) : X.Valid (large X q ids) :=
  (run_allowed X _ _ ids).1

theorem large_only {ids : List ι} {i : ι} (hi : i ∈ (large X q ids).tasks) :
    i ∈ ids ∧ X.capacity ≤ q * X.height i := by
  obtain ⟨hl,_,h⟩ := (run_allowed X (positions X q ids) (big X q) ids).2 i hi
  exact ⟨hl,of_decide_eq_true h⟩

theorem large_max {ids : List ι} (hn : ids.Nodup) {s : Finset ι}
    (hs : X.Feasible s) (hbig : ∀ i ∈ s, i ∈ ids ∧ X.capacity ≤ q * X.height i) :
    X.value s ≤ X.value (large X q ids).tasks := by
  by_cases hq : q = 0
  · have : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh := (hbig i hi).2
      simp only [hq,Nat.cast_zero,zero_mul] at hh
      exact X.cap_pos.not_ge hh
    simpa [this,Instance.value] using X.value_nonneg (large X q ids).tasks
  obtain ⟨y,hy⟩ := hs
  have pq : 0 < (q : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have low : ∀ h ∈ heights X q ids, X.capacity/q ≤ h := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    rw [div_le_iff₀ pq,mul_comm]
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hc : X.capacity ≤ q*(X.capacity/q) := by rw [mul_div_cancel₀ _ pq.ne']
  have mem : ∀ i ∈ s, X.height i ∈ heights X q ids := by
    intro i hi
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨(hbig i hi).1,decide_eq_true (hbig i hi).2⟩,rfl⟩
  obtain ⟨x,hx,hg,_⟩ := compress hy (B := [0]) (by simp) (by simp)
    (div_pos X.cap_pos pq) low hc mem
  exact run_max X (positions X q ids) (big X q) hn (a := ⟨s,x⟩)
    ⟨hx,fun i hi => ⟨(hbig i hi).1,(hg i hi).1,decide_eq_true (hbig i hi).2⟩⟩

theorem large_optimal {ids : List ι} (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (hbig : ∀ i, X.capacity ≤ q * X.height i) :
    X.Optimal (large X q ids) :=
  ⟨large_valid X q ids,fun _ hs => large_max X q hn hs (fun i _ => ⟨all i,hbig i⟩)⟩

omit [DecidableEq ι] in
theorem positions_bound (ids : List ι) : (positions X q ids).length ≤ (ids.length+1)^q := by
  rw [positions,grid_length,heights,List.length_map,List.length_singleton,one_mul]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (List.length_filter_le _ _)) _

def trialBound (q n : ℕ) := n * ((1+n*((n+1)^q+1))^q * ((n+1)^q+1))

theorem large_trials {ids : List ι} (hn : ids.Nodup) :
    trials X (positions X q ids) (big X q) (X.arrivals ids).reverse [] ≤
      trialBound q ids.length := by
  have hb := Nat.succ_le_succ (positions_bound X q ids)
  refine (run_trials X (positions X q ids) (big X q) hn
    (q := q) (fun _ _ _ h => of_decide_eq_true h)).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _) _) hb)

end SAP.Explicit
