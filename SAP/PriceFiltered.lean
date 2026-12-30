/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceThreshold

@[expose] public section

/-! The previous gap solver applies after removing every unselected
mark from the comparison. Omission sets are charged only on small tasks. -/
namespace SAP.Quantitative.Price
open Finset
noncomputable section
variable {ι : Type} [DecidableEq ι] (P : Classes ι) (V : Plan) (y : ι → ℝ)
    (D : ι → Bool) (a : Bool) (U : Finset ι) (r t : ℕ)

def filtered : Classes ι := { P with s := P.rest ∪ marks P V y a U r }
def eliminated := P.s.filter fun i => Drop (V.scale (level P V y a U r i)) (P.X.height i) t
def keeps := (near P V y a U r \ omitNames P V y D a U r) \ eliminated P V y a U r t

theorem thinned : ∃ t ∈ range trials,
    trials*P.X.value (eliminated P V y a U r t) ≤ P.X.value P.s := by
  have h : ∑ t ∈ range trials, P.X.value (eliminated P V y a U r t) ≤ P.X.value P.s := by
    simp only [eliminated,Instance.value,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    let p := V.scale (level P V y a U r i)
    by_cases he : ∃ j ∈ range trials, Drop p (P.X.height i) j
    · obtain ⟨j,hj,h⟩ := he
      rw [sum_eq_single_of_mem j hj,ite_eq_left h]
      intro l _ hl
      exact ite_eq_right fun e => hl (once (V.positive _) e h)
    push Not at he
    rw [sum_eq_zero fun j hj => ite_eq_right (he j hj)]
    exact P.X.profit_nonneg _
  have s : ∑ t ∈ range trials, (trials:ℚ)*P.X.value (eliminated P V y a U r t) ≤
      ∑ _ ∈ range trials, P.X.value P.s := by
    rw [← mul_sum,sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  exact exists_le_of_sum_le (nonempty_range_iff.mpr (by unfold trials; positivity)) s

variable {P V y D a U r t}
theorem base (hu : U ⊆ (graph P y D V.δ).left a) (r : ℕ) :
    let Q := filtered P V y a U r
    Q.s ⊆ P.s ∧ Q.H = marks P V y a U r ∧ Q.rest = P.rest ∧ Q.M = P.M ∧
    Q.near = near P V y a U r := by
  let Q := filtered P V y a U r
  let M := marks P V y a U r
  have hh : M ⊆ P.H := fun _ h => (mem_left (hu (mem_filter.mp h).1)).1
  have ht : Q.H = M := by
    ext i
    constructor
    · intro hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      exact (mem_union.mp h).resolve_left fun e => (mem_filter.mp e).2 h'
    · exact fun h => mem_filter.mpr ⟨mem_union_right _ h,(mem_filter.mp (hh h)).2⟩
  have hr : Q.rest = P.rest := by
    ext i
    constructor
    · intro hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      exact (mem_union.mp h).resolve_right fun e => h' (mem_filter.mp (hh e)).2
    · exact fun h => mem_filter.mpr ⟨mem_union_left _ h,(mem_filter.mp h).2⟩
  refine ⟨union_subset (filter_subset _ _) (hh.trans (filter_subset _ _)),ht,hr,
    by change Q.M = _; rw [Classes.M,hr]; rfl,?_⟩
  have e : Q.small = P.small := by rw [Classes.small,hr]; rfl
  change Q.near = _
  rw [Classes.near,e]
  ext i
  rw [near,mem_filter,mem_filter,meets,live,Classes.marks,Classes.marks,ht]
  exact and_congr_right fun _ => ⟨fun ⟨j,hj⟩ => ⟨j,mem_inter.mpr
    ⟨mem_filter.mpr ⟨hh (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩,(mem_filter.mp hj).1⟩⟩,
    fun ⟨j,hj⟩ => ⟨j,mem_filter.mpr ⟨(mem_inter.mp hj).2,(mem_filter.mp (mem_inter.mp hj).1).2⟩⟩⟩

theorem kept {i : ι} (h : i ∈ keeps P V y D a U r t) :
    i ∈ near P V y a U r ∧ i ∉ omitNames P V y D a U r ∧
      ¬ Drop (V.scale (level P V y a U r i)) (P.X.height i) t := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp h
  obtain ⟨hi,hx⟩ := mem_sdiff.mp h
  exact ⟨hi,hx,fun hd => hn (mem_filter.mpr ⟨Position.sub_near P (near_sub hi),hd⟩)⟩

end
end SAP.Quantitative.Price
