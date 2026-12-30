/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadGreedy

@[expose] public section

/-!
# Certifying the capped volume of a dissection

For any monotone potential, the score is at most its increase
plus the heights of reservations it does not cover. This invariant
composes under both adjacent concatenation and a local capped
addition. Applied to the expansions of the greedy solution it
bounds the score by four times the accepted height.
-/
namespace SAP.Quantitative.Trim.Broad
open Finset
variable {ι : Type}

structure Stock (ι : Type) where
  jobs : Finset ι
  L : ι → ℚ
  R : ι → ℚ

namespace Stock
variable (X : Instance ι) (S : Stock ι)

def demand (F : ℚ → ℚ) (i : ι) :=
  if S.R i - S.L i ≤ F (S.R i) - F (S.L i) then 0 else X.height i

def bill (F : ℚ → ℚ) := S.jobs.sum (S.demand X F)

def Funded (l r b : ℚ) := ∀ F, Monotone F → b ≤ F r - F l + S.bill X F

def Fit := ∀ i ∈ S.jobs, S.L i + X.height i ≤ S.R i

def collect [LinearOrder ι] := greedy X S.L S.R S.jobs

theorem bill_pos (F : ℚ → ℚ) : 0 ≤ S.bill X F := by
  apply sum_nonneg
  intro i _
  unfold demand
  split
  · exact le_rfl
  · exact (X.pos i).le

variable [LinearOrder ι] (T : Stock ι)

def join : Stock ι :=
  ⟨S.jobs ∪ T.jobs,fun i => if i ∈ S.jobs then S.L i else T.L i,
    fun i => if i ∈ S.jobs then S.R i else T.R i⟩

variable {X S T} {l u r b c d : ℚ}

theorem bill_join (hd : Disjoint S.jobs T.jobs) (X : Instance ι) (F : ℚ → ℚ) :
    (S.join T).bill X F = S.bill X F + T.bill X F := by
  change (S.jobs ∪ T.jobs).sum ((S.join T).demand X F) = _
  rw [sum_union hd]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => by simp [demand,join,hi]
  · exact sum_congr rfl fun i hi => by simp [demand,join,disjoint_right.mp hd hi]

theorem Funded.join (h : S.Funded X l u b) (g : T.Funded X u r c)
    (hd : Disjoint S.jobs T.jobs) : (S.join T).Funded X l r (b+c) := by
  intro F hF
  rw [bill_join hd]
  linarith only [h F hF,g F hF]

theorem Funded.local (h : S.Funded X l r b) (hd : Disjoint S.jobs T.jobs)
    (ht : ∀ i ∈ T.jobs, T.L i = l ∧ T.R i = r)
    (hc : d ≤ r-l) (hv : d ≤ b + T.jobs.sum X.height) :
    (S.join T).Funded X l r d := by
  intro F hF
  rw [bill_join hd]
  by_cases he : r-l ≤ F r - F l
  · exact (hc.trans he).trans (le_add_of_nonneg_right (add_nonneg
      (S.bill_pos X F) (T.bill_pos X F)))
  have hh : T.bill X F = T.jobs.sum X.height := sum_congr rfl fun i hi => by
    obtain ⟨hl,hr⟩ := ht i hi
    simp [demand,hl,hr,he]
  rw [hh]
  linarith only [hv,h F hF]

theorem Funded.bound (h : S.Funded X l r b) (hf : S.Fit X) :
    b ≤ 4 * (S.collect X).tasks.sum X.height := by
  let a := S.collect X
  obtain ⟨_,hs,hc⟩ := greedy_spec hf
  let F := potential a.tasks (expandL X a) (expandR X a)
  have he : F r - F l ≤ 3*a.tasks.sum X.height := by
    rw [mul_sum]
    refine le_trans (potential_upper a.tasks (expandL X a) (expandR X a) (fun i _ => ?_) l r) (sum_le_sum ?_)
    · unfold expandL expandR
      linarith only [X.pos i]
    · intro i _
      unfold expandL expandR
      exact le_of_eq (by ring)
  have hb : S.bill X F ≤ a.tasks.sum X.height := by
    have hh : S.bill X F = a.tasks.sum (S.demand X F) := by
      symm
      apply sum_subset hs
      intro i hi hn
      have hw : S.R i - S.L i ≤ F (S.R i) - F (S.L i) :=
        potential_lower (hc i hi hn)
          ((le_add_of_nonneg_right (X.pos i).le).trans (hf _ hi))
      exact ite_eq_left hw
    rw [hh]
    exact sum_le_sum fun i _ => by unfold demand; split; exact (X.pos i).le; exact le_rfl
  change b ≤ 4 * a.tasks.sum X.height
  linarith only [he,hb,h F (monotone _ _ _)]

theorem Funded.profit (h : S.Funded X l r b) (hf : S.Fit X) {v : ℚ} (hv : 0 ≤ v)
    (hp : ∀ i ∈ S.jobs, v * X.height i ≤ X.profit i) :
    v*b ≤ 4 * X.value (S.collect X).tasks := by
  have hh : v * (S.collect X).tasks.sum X.height ≤ X.value (S.collect X).tasks := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => hp _ ((greedy_spec hf).2.1 hi)
  linarith only [hh,mul_le_mul_of_nonneg_left (h.bound hf) hv]

end Stock
end SAP.Quantitative.Trim.Broad
