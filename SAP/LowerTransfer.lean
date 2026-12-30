/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic
public import SAP.LowerAggregate

@[expose] public section

/-!
# From layout certificates to a test on the returned SAP profit

The theorem here is conditional. Constructing the SAP instance and these
certificates from a list of tests and establishing hardness for the lists
are separate parts of the reduction. A certificate in the No case is
required for every feasible set, allowing arbitrary real addresses.
-/

namespace SAP.Lower
open Finset

structure Replication (n₀ n D P : ℕ) (ξ : ℚ) : Prop where
  positive : 0 < n₀
  large : 100 ≤ ξ*n₀
  copies : D = n₀^2
  total : n = n₀*D
  selectors : (P : ℚ) = p*n₀

variable {ι γ β : Type} [DecidableEq γ] {n₀ n D P : ℕ} {ξ c ρ : ℚ}

theorem Replication.total_pos (h : Replication n₀ n D P ξ) : 0 < (n : ℚ) := by
  rw [h.total, h.copies]
  have hp := h.positive
  positivity

/-- The selected set of the Yes layout. `c` scales all profits to integers.
The loss from the omitted triples is kept separate from the dividers. -/
def YesLayout (X : SAP.Instance ι) (n D P : ℕ) (ξ c : ℚ) : Prop :=
  ∃ (s : Finset ι) (w : ℕ), X.Feasible s ∧ (t-ξ)*n ≤ w ∧
    (b*n-P*((D : ℚ)-1)-3*((D : ℚ)+P-1)+P*D-2*P+w)*c ≤ X.value s

/-- The three alternatives in the soundness argument. In the last case
the guard profit loss is one per internal divider position of each gap. -/
inductive Accounting (cells : Finset ℕ) (n D P : ℕ) (rank : ℕ → Fin (n+1))
    (r : β → Fin (n+1)) (v₀ : ℚ) : Prop where
  | anchor (loss : v₀ ≤ b*n+p*n-2*P+3*(n : ℚ)/4-u*n) :
      Accounting cells n D P rank r v₀
  | complement (g h a z j : ℚ) (slot₀ : g+h ≤ 2*n) (slotR : a+z+j*D ≤ 2*n)
      (loss : v₀ ≤ g+h+a+z+j*D+slope*p*n+3*((n : ℚ)-1)+2*u*n+3+v*n) :
      Accounting cells n D P rank r v₀
  | gaps {κ : Type} [Fintype κ] (L : Partition κ β n D P rank r)
      (cover : L.cells = cells)
      (loss : v₀ ≤ (∑ i, L.net i)+3*((n : ℚ)-1)+2*u*n+3+2*v*n) :
      Accounting cells n D P rank r v₀

theorem yes_profit {X : SAP.Instance ι} (h : Replication n₀ n D P ξ)
    (hc : 0 < c) (hy : YesLayout X n D P ξ c) :
    ∃ s, X.Feasible s ∧ (b+t-2*ξ)*n*c ≤ X.value s := by
  obtain ⟨s,w,hs,hw,hv⟩ := hy
  refine ⟨s,hs, (mul_le_mul_of_nonneg_right ?_ hc.le).trans hv⟩
  apply yes_transfer (n₀ := n₀) (D := D) (P := P) (reward := w) _ h.large _ h.selectors _ hw le_rfl
  · exact_mod_cast h.positive
  · exact_mod_cast h.copies
  · exact_mod_cast h.total

theorem no_profit {cells : Finset ℕ} {batch : ℕ → γ} {rank : ℕ → Fin (n+1)}
    {r : β → Fin (n+1)} {v₀ : ℚ} (h : Replication n₀ n D P ξ) (hξ : 0 ≤ ξ)
    (hc : Consecutive batch id)
    (hm : ∀ w, (cells.filter (fun i => batch i = w)).card ≤ n₀)
    (hno : NoPromise cells batch rank ξ) (hv : Accounting cells n D P rank r v₀) :
    v₀ ≤ (b+f+2*ξ)*n := by
  have he : (b+f)*n ≤ (b+f+2*ξ)*n :=
    mul_le_mul_of_nonneg_right (by linarith) h.total_pos.le
  cases hv with
  | anchor h₁ => exact (missing_anchor (by positivity) h₁).trans he
  | complement _ _ _ _ _ h₀ hR h₁ => exact (missing_complement h₀ hR h₁).trans he
  | gaps L heq h₁ =>
      subst cells
      exact L.no_bound hc hm hno h.large h.selectors h.copies h.total h₁

/-- A distinguisher for the list promises from an approximation at the
original SAP capacity, conditional on the layout certificates. -/
theorem threshold_test {X : SAP.Instance ι} {s : Finset ι} {y : ι → ℚ}
    {cells : Finset ℕ} {batch : ℕ → γ} {rank : ℕ → Fin (n+1)} {r : β → Fin (n+1)}
    (h : Replication n₀ n D P ξ) (hc : 0 < c)
    (hρ : 1 ≤ ρ) (hsep : Separates ρ ξ) (ha : X.Approx ρ s y)
    (hbatch : Consecutive batch id)
    (hm : ∀ w, (cells.filter (fun i => batch i = w)).card ≤ n₀) :
    (YesLayout X n D P ξ c → (b+f+2*ξ)*n*c < X.value s) ∧
    (NoPromise cells batch rank ξ →
      (∀ a, X.Feasible a → Accounting cells n D P rank r (X.value a/c)) →
      X.value s ≤ (b+f+2*ξ)*n*c) := by
  constructor
  · intro hy
    obtain ⟨a,hfeas,hv⟩ := yes_profit h hc hy
    have hu := hv.trans (ha.2 _ hfeas)
    have hl := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsep.2.2 h.total_pos) hc
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ ρ by linarith)]
  · intro hno hcert
    exact (div_le_iff₀ hc).mp (no_profit h hsep.1.le hbatch hm hno (hcert s ⟨_,ha.1⟩))

end SAP.Lower
