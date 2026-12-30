/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeAddresses

@[expose] public section

/-!
# One-sided recovery in a fixed stack

Recover at least a fraction 1 - 2⁻⁹ of every spread comparison that is
clear on the ceiling. The stack is kept in full. There are at most as
many cell trials as input tasks, each using a single cell.
-/
namespace SAP.Quantitative.Rows.Bands
open Finset Cells

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {X : Instance ι} {m : ℕ} (T : Schedule X m) (rows a : Answer ι)

def small := (levels X rows).biUnion (chosen T rows a)

def addr (i : ι) := within T rows a (bucket X rows i) i

def recover := combine a (small T rows a) (addr T rows a)

theorem mem_small {i : ι} (hi : i ∈ small T rows a) :
    bucket X rows i ∈ levels X rows ∧ i ∈ chosen T rows a (bucket X rows i) := by
  obtain ⟨n,hn,hi⟩ := mem_biUnion.mp hi
  rw [((within_spec T rows a hn).2 i hi).1.1]
  exact ⟨hn,hi⟩

theorem small_spec {i : ι} (hi : i ∈ small T rows a) :
    Eligible X rows a (bucket X rows i) i ∧
    lo X (bucket X rows i) ≤ addr T rows a i ∧
    addr T rows a i + X.height i ≤ lo X (bucket X rows i) + size (bucket X rows i) := by
  obtain ⟨hn,hc⟩ := mem_small T rows a hi
  exact (within_spec T rows a hn).2 i hc

theorem small_fits : X.Fits (small T rows a) (fun i => (addr T rows a i:ℝ)) := by
  have across (i j : ι) (hi : i ∈ small T rows a) (hj : j ∈ small T rows a)
      (he : bucket X rows j < bucket X rows i) :
      (addr T rows a i:ℝ) + X.height i ≤ addr T rows a j := by
    have hu := (small_spec T rows a hi).2.2
    have hl := (small_spec T rows a hj).2.1
    exact_mod_cast (hu.trans (sep X he)).trans hl
  constructor
  · intro i hi
    obtain ⟨hn,hc⟩ := mem_small T rows a hi
    exact (within_spec T rows a hn).1.bottom i hc
  · intro i hi
    obtain ⟨hn,hc⟩ := mem_small T rows a hi
    exact (within_spec T rows a hn).1.top i hc
  · intro i hi j hj ne hm
    rcases lt_trichotomy (bucket X rows i) (bucket X rows j) with he | he | he
    · exact Or.inr (across j i hj hi he)
    · obtain ⟨hn,hc⟩ := mem_small T rows a hi
      have hd := (mem_small T rows a hj).2
      unfold addr
      rw [← he] at hd ⊢
      exact (within_spec T rows a hn).1.sep i hc j hd ne hm
    · exact Or.inl (across i j hi hj he)

theorem recover_spec (ha : X.Valid a) :
    X.Valid (recover T rows a) ∧
    X.value (recover T rows a).tasks = X.value a.tasks + X.value (small T rows a) := by
  apply combine_valid (lo := lo X) (w := size) ha (small_fits T rows a)
  intro i hi
  obtain ⟨⟨_,hne,hj⟩,hb⟩ := small_spec T rows a hi
  exact ⟨_,⟨hne,fun j h hm => Or.inr (hj j h hm)⟩,hb⟩

theorem small_value : X.value (small T rows a) =
    ∑ n ∈ levels X rows, X.value (chosen T rows a n) := by
  apply sum_biUnion
  intro n hn k hk hne
  apply disjoint_left.mpr
  intro i hi hj
  exact hne ((((within_spec T rows a hn).2 i hi).1.1).symm.trans
    ((within_spec T rows a hk).2 i hj).1.1)

variable {rows a} {s : Finset ι}

theorem recover_bound (ha : X.Valid a) (hs : Spread X rows s) (ho : Offered X rows a s) :
    X.value a.tasks + (1-ε)*X.value s ≤ X.value (recover T rows a).tasks := by
  rw [(recover_spec T rows a ha).2,small_value]
  apply add_le_add_right
  have he : X.value s =
      ∑ n ∈ levels X rows, X.value (s.filter fun i => bucket X rows i = n) := by
    symm
    exact sum_fiberwise_of_maps_to
      (fun i hi => mem_image_of_mem (bucket X rows)
        (mem_filter.mpr ⟨mem_univ i,hs.pos hi⟩)) X.profit
  rw [he,mul_sum]
  let tag : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  exact sum_le_sum fun _ hn => (selected T rows a tag hn).2 s hs ho

theorem recover_score {scale : ℝ} (hsc : 0 ≤ scale)
    (ha : X.Valid a) (hs : Spread X rows s) (ho : Offered X rows a s) :
    scale*(X.value a.tasks:ℝ) + (1-1/2^9)*(scale*(X.value s:ℝ)) ≤
      scale*(X.value (recover T rows a).tasks:ℝ) := by
  have hv : (X.value a.tasks:ℝ) + (1-1/2^9)*(X.value s:ℝ) ≤
      (X.value (recover T rows a).tasks:ℝ) := by
    have := recover_bound T ha hs ho
    unfold ε at this
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
      Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr this
  rw [mul_left_comm (1-1/2^9:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left hv hsc

end SAP.Quantitative.Rows.Bands
