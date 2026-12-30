/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotLanes

@[expose] public section

/-!
# Comparing the exact lane trial with a marked packing

The comparison may prescribe any independent set of jobs in each
lane. All path rewards, gap rewards and job profits are recovered
together, with the original height used in the output.
-/
namespace SAP.Quantitative.Path.Slots.Trial
open Finset Cells
variable {ι E : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m k : ℕ}
    (T : Schedule X m) (P : Trial ι E m) {lo h : ℚ}

def reserve (m : ℕ) (s : Finset ι) (f : ι → Fin k) (j : Label ι m) :=
  Sum.elim (fun i => if i ∈ s then some (f i) else none) (fun _ => none) (ofLex j)

omit [Fintype ι] in
theorem reserve_mem {s : Finset ι} {f : ι → Fin k} {c : Fin k} {j : Label ι m}
    (he : reserve m s f j = some c) : ∃ i ∈ s, j = orig i ∧ f i = c := by
  rcases Slots.cases j with ⟨i,rfl⟩ | ⟨t,rfl⟩
  · change (if i ∈ s then some (f i) else none) = some c at he
    split at he
    next hi => exact ⟨i,hi,rfl,Option.some.inj he⟩
    next => contradiction
  · exact nomatch he

theorem reserve_value (s : Finset ι) (f : ι → Fin k) :
    (data T).value (assigned (reserve m s f)) = X.value s := by
  have he : assigned (back (reserve m s f)) = s := by
    ext i
    rw [assigned,mem_filter,and_iff_right (mem_univ _)]
    change (if i ∈ s then some (f i) else none).isSome = true ↔ _
    split <;> simp_all
  rw [assigned_eq (fun _ => rfl),he,value]

variable {T P} {es : List E} {s : Finset ι} {f : ι → Fin k}

omit [Fintype ι] in
theorem reservation (lo : ℚ) (hp : ∀ i ∈ s, Eligible T P es i ∧ h/2 < X.height i ∧ X.height i ≤ h)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → f i ≠ f j) :
    (laneMarks T P k h).Reservation (laneBoard T k lo h) (bundles ι m k) es (reserve m s f) := by
  constructor
  · exact fun _ c _ => List.mem_finRange c
  · intro j c hc
    obtain ⟨i,hi,rfl,rfl⟩ := reserve_mem (takes.mp hc)
    exact lane_offered.mpr (hp i hi)
  · intro i j ne hm c hi₁ hj₁
    obtain ⟨i,hi,rfl,he⟩ := reserve_mem (takes.mp hi₁)
    obtain ⟨j,hj,rfl,hg⟩ := reserve_mem (takes.mp hj₁)
    exact hf _ hi _ hj (fun e => ne (by rw [e])) ((meet T _ _).mp hm) (he.trans hg.symm)

omit [LinearOrder ι] in
theorem vacant (b : Lanes X k lo h) (T : Schedule X m) :
    Fractional (data T) (laneBoard T k lo h).width (1/32) (fun _ _ => 0) := by
  refine ⟨(b.bounds T).positive,fun _ _ => le_rfl,fun _ => by simp,?_,?_⟩
  · exact fun _ _ he => (lt_irrefl _ he).elim
  · intro c t
    simpa using ((b.bounds T).positive c).le

variable (T P) [DecidableEq E] (b : Lanes X k lo h)

def exactLanes := extract lo h ((laneMarks T P k h).joint (laneBoard T k lo h)
  (bundles ι m k) (b.bounds T) (1/32) (by norm_num) le_rfl)

theorem exactLanes_spec :
    let a := exactLanes T P b
    Valid T P lo (k*h) a ∧
    ∀ es, P.Ordered es → ∀ s,
      (∀ i ∈ s, Eligible T P es i ∧ h/2 < X.height i ∧ X.height i ≤ h) →
      ∀ f : ι → Fin k, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → X.Meet i j → f i ≠ f j) →
      P.prize none es + X.value s ≤ P.prize none a.marks + X.value a.body.tasks := by
  obtain ⟨hv,hs⟩ := (laneMarks T P k h).joint_spec (laneBoard T k lo h)
    (bundles ι m k) (b.bounds T) (1/32) (by norm_num) le_rfl
  refine ⟨extraction_valid hv b,?_⟩
  intro es ho s hp f hf
  have hh := hs es ho _ (reservation lo hp hf) _ (vacant b T) (fun _ _ he => (lt_irrefl _ he).elim)
  erw [lane_prize T P k h,lane_prize T P k h,reserve_value,add_assoc _ ((data T).value _)
    ((data T).value _),extraction_value hv] at hh
  simp only [fractionalValue,mul_zero,sum_const_zero,add_zero] at hh
  exact hh

end SAP.Quantitative.Path.Slots.Trial
