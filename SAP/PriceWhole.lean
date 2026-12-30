/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceList
public import SAP.PriceScore
public import SAP.CellsTinyBase

@[expose] public section

/-! Payment on the full time interval. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Tiny.Layer (Table cash credit credit_add credit_mul clean)
open Cutoff (payment e n)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P : Classes ι} {m : ℕ} (T : Schedule P.X m)
    {V : Plan} {R : ℚ} {r t : ℕ} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {U : Finset ι} {w : ι → ℚ}

theorem full (hy : P.X.Fits P.s y) (hu : U ⊆ (graph P y D V.δ).left a)
    (hr : 4*K*P.r ≤ R) {H : Table ι}
    (h : (invoice P V y D a U r t w).Covers T (indices T V R r) (clean P T) H) :
    credit T w 0 m + P.X.value (marks P V y a U r) +
      factor * P.X.value (keeps P V y D a U r t) ≤ P.X.value (H 0 m).tasks := by
  let I := invoice P V y D a U r t w
  have hh : I.fromTall (indices T V R r) = marks P V y a U r :=
    filter_true_of_mem fun _ hj => included T hy hu hr hj
  have hs : I.fromSmall (indices T V R r) = keeps P V y D a U r t :=
    filter_true_of_mem fun _ hi => included_small T hy hu hr hi
  have hc := h 0 m (Nat.zero_le _) le_rfl (fun _ _ => .inr (Nat.zero_le _))
    (fun _ _ => .inl (T.ends _))
  change credit T (I.target _ P.X) 0 m ≤ _ at hc
  unfold Invoice.target at hc
  rw [hh,hs,credit_add,credit_add,credit_mul,
    Tiny.Layer.all_cash,Tiny.Layer.all_cash] at hc
  exact hc

theorem billed (hu : U ⊆ (graph P y D V.δ).left a) (r t : ℕ) :
    (1-8*e)*bench P V y D a U r t ≤
      credit T (payment (filtered P V y a U r)) 0 m + P.X.value (marks P V y a U r) +
        factor*P.X.value (keeps P V y D a U r t) := by
  let Q := filtered P V y a U r
  let W := keeps P V y D a U r t
  have hh : Q.H = marks P V y a U r := (base hu r).2.1
  have pay : credit T (payment Q) 0 m = (1-e)^2/2*P.X.value Q.M + (1-e)^2*P.X.value Q.I := by
    change credit T (fun i => (1-e)^2/2*cash P.X Q.M i + (1-e)^2*cash P.X Q.I i) 0 m = _
    rw [credit_add,credit_mul,credit_mul,Tiny.Layer.all_cash,Tiny.Layer.all_cash]
  rw [pay,← hh]
  change (1-8*e)*(P.X.value Q.H + P.X.value Q.M/2 + P.X.value Q.I + P.X.value W) ≤ _
  have h : 1-8*e ≤ (1-e)^2 := by norm_num [e,n]
  linarith only [mul_le_mul_of_nonneg_right factor_ge (P.X.value_nonneg W),
    mul_le_mul_of_nonneg_right h (P.X.value_nonneg Q.M),
    mul_le_mul_of_nonneg_right h (P.X.value_nonneg Q.I),
    mul_le_mul_of_nonneg_right (show 1-8*e ≤ 1 by norm_num [e,n]) (P.X.value_nonneg Q.H)]

end SAP.Quantitative.Price.Layer
