/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointBlock

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

namespace Color
variable (X : Instance ι) (V : Finset ι) (support : ι → ι)

def shifted (r : ℕ) := V.filter (fun i => safe r (X.height (support i)))

theorem shift :
    ∃ r ∈ Finset.range 8, 3 * X.value V ≤ 4 * X.value (shifted X V support r) := by
  let f (r : ℕ) := X.value (shifted X V support r)
  have he : 6*X.value V ≤ ∑ r ∈ Finset.range 8, f r := by
    simp only [f,shifted,Instance.value,sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast many (X.height (support i))) (X.profit_nonneg i)
  obtain ⟨r,hr,h⟩ := exists_max_image (Finset.range 8) f (nonempty_range_iff.mpr (by decide))
  have hl := he.trans (sum_le_sum h)
  rw [sum_const,card_range,nsmul_eq_mul] at hl
  norm_num only [Nat.cast_ofNat] at hl
  exact ⟨r,hr,show 3 * X.value V ≤ 4 * f r by linarith only [hl]⟩

variable (ids : List ι) (r : ℕ)
def index (i : ι) := (ids.map (fun j => block r (X.height j))).idxOf (block r (X.height i))

theorem below (all : ∀ i, i ∈ ids) (i : ι) : index X ids r i < ids.length := by
  have hi : block r (X.height i) ∈ ids.map (fun j => block r (X.height j)) :=
    List.mem_map.mpr ⟨i,all i,rfl⟩
  exact (List.idxOf_lt_length_iff.mpr hi).trans_eq (List.length_map _)

theorem unique (all : ∀ i, i ∈ ids) {i j : ι} (h : index X ids r i = index X ids r j) :
    block r (X.height i) = block r (X.height j) := by
  let L := ids.map fun k => block r (X.height k)
  have he (k : ι) : L[index X ids r k]'(by simpa [L] using below X ids r all k) =
      block r (X.height k) := List.getElem_idxOf _
  have hi := he i
  simp only [h] at hi
  exact hi.symm.trans (he j)

end Color
end SAP.Joint
