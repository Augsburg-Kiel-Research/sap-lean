/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeChannelSearch

@[expose] public section

/-!
# The near-origin comparison with unknown flush rows

The local search keeps the full row value and half the profit of
tasks whose far limit in the chosen zone is at most `2^300` times
their height. The supplied time path and addresses occur only in
the proof of this bound.
-/
namespace SAP.Quantitative.Trim.Scene
open Finset Tile Rows Time
variable {ι : Type} [LinearOrder ι] [Fintype ι] (X : Instance ι) (all : Finset ι)

def close : Search ι := fun A b c =>
  (near (A.D X all) X (A.test X all) (Zone.values X A.p A.q A.d)
    (2^300) (A.left.extent X) c).solve b

variable {X all} {a : Answer ι} {l t r : ℚ} {w : Route ι} {j k : ι}
    {d : Zone} {s : Finset ι} {y : ι → ℝ} {p q : ℚ}

set_option exponentiation.threshold 320 in
theorem close_bound (ha : Flush X a) (hd : Disjoint all a.tasks)
    (hl : l ∈ ends X) (hr : r ∈ ends X) (ht : t ∈ ends X)
    (hx : lower X a j ≤ upper X a j) (hy : lower X a k ≤ upper X a k)
    (hj : X.Active j t) (hk : X.Active k t) (h₁ : l ≤ X.start j) (h₂ : X.stop k ≤ r)
    (hp : p = min (lower X a j) (lower X a k))
    (hq : q = max (lower X a j) (lower X a k))
    (hs : ∀ i ∈ s, i ∈ all ∧ X.Active i t ∧ X.start j ≤ X.start i ∧ X.stop i ≤ X.stop k)
    (hw : Windows.InWindows X (lower X a) (upper X a) s y)
    (hz : ∀ i ∈ s, Zone.In X a y p q d i)
    (hh : ∀ i ∈ s, High X (fun i => Zone.reach X a p q i d) i) :
    ∃ b ∈ menu X all (close X all), (course X).src b = node X a l ∧
      (course X).dst b = node X a r ∧
      X.value (born X a.tasks l r) + X.value s/2 ≤ Tile.pay X b := by
  subst p q
  obtain ⟨w,hg,hc,h,hn,hm,he,ho⟩ := lift ha hd hl hr ht hx hy hj hk h₁ h₂ d
  let A := ref X a l t r w j k d
  rw [← he]
  apply extend (s := s) hg hc h hn hm ha ho hs
  intro b c x ho
  have hw' := Zone.local_windows hc.left.lo hc.left.order hc.left.hi hw hz
  have hg' (i : ι) (hi : i ∈ s) :
      Zone.reach X a A.p A.q i A.d ≤ (↑((2:ℕ)^300) : ℚ) * X.height i := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact hh i hi
  obtain ⟨z,hz,hp⟩ := Offer.high ho.offer (mem_insert_self _ _) hg' hw' (fun _ hi => (hs _ hi).2.1)
  exact ⟨z,hz,(History.solve_spec hz).pack,hp⟩

end SAP.Quantitative.Trim.Scene
