/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerReplicate
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # Ordering the occurrences by point, copy and original position -/

namespace SAP.Lower
open Finset
variable {n₀ m₀ n m P D : ℕ} {ξ : ℚ}

private def key {k : ℕ} (a : ℕ) (b : Fin k) := a*k+b.val

private theorem key_first {k a c : ℕ} {b d : Fin k} (h : key a b ≤ key c d) : a ≤ c := by
  by_contra! h'
  have hu := Nat.mul_le_mul_right k h'
  rw [Nat.succ_mul] at hu
  unfold key at h
  omega

private theorem key_unique {k a c : ℕ} {b d : Fin k} (h : key a b = key c d) :
    a = c ∧ b = d := by
  have he := le_antisymm (key_first h.le) (key_first h.ge)
  subst c
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩

namespace Tests

variable (T : Tests n₀ m₀)

private def code (x : Fin D × Fin n₀) := key (key (T.point x.2) x.1) x.2

private theorem unique : Function.Injective (T.code (D := D)) := by
  intro x y he
  obtain ⟨ht,hi⟩ := key_unique he
  exact Prod.ext (key_unique ht).2 hi

private structure Tagged (D n₀ : ℕ) where
  val : Fin D × Fin n₀

private def pairs : Tagged D n₀ ≃ Fin D × Fin n₀ :=
  ⟨Tagged.val,Tagged.mk,fun _ => rfl,fun _ => rfl⟩

private theorem monotone_index (hn : 0 < n) (he : n = n₀*D) :
    ∃ index : ℕ → Fin D × Fin n₀, Set.BijOn index (↑(Icc 1 n) : Set ℕ) Set.univ ∧
      ∀ i j, i ≤ j → T.code (index i) ≤ T.code (index j) := by
  let _ : LinearOrder (Tagged D n₀) := LinearOrder.lift' (fun x => T.code x.val)
    (fun _ _ h => pairs.injective (T.unique h))
  let _ : Fintype (Tagged D n₀) := Fintype.ofEquiv _ pairs.symm
  have hc : Fintype.card (Tagged D n₀) = n := by rw [Fintype.card_congr pairs];simp [he,Nat.mul_comm]
  let e := Fintype.orderIsoFinOfCardEq (Tagged D n₀) hc
  let clip (i : ℕ) : Fin n := ⟨min (i-1) (n-1),by omega⟩
  let idx (i : ℕ) := (e (clip i)).val
  refine ⟨idx,⟨fun _ _ => Set.mem_univ _,?_,?_⟩,?_⟩
  · intro i hi j hj hij
    obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
    obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
    have hu := congrArg Fin.val (e.injective (pairs.injective hij))
    change min (i-1) (n-1) = min (j-1) (n-1) at hu
    omega
  · intro x _
    obtain ⟨i,hi⟩ := e.surjective ⟨x⟩
    refine ⟨i.val+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    have heq : x = (e i).val := (congrArg Tagged.val hi).symm
    rw [heq]
    apply congrArg (fun k => (e k).val)
    apply Fin.ext
    change min (i.val+1-1) (n-1) = i.val
    omega
  · intro i j hij
    have hu : clip i ≤ clip j := by
      change min (i-1) (n-1) ≤ min (j-1) (n-1)
      omega
    exact e.monotone hu

theorem ordered_index (hn : 0 < n) (he : n = n₀*D) :
    ∃ index : ℕ → Fin D × Fin n₀, Set.BijOn index (↑(Icc 1 n) : Set ℕ) Set.univ ∧
      Consecutive (fun i => T.point (index i).2) id ∧
      Consecutive (fun i => ((index i).1,T.point (index i).2)) id := by
  obtain ⟨idx,hb,hm⟩ := T.monotone_index hn he
  have hc (i j) (h : i ≤ j) := key_first (hm i j h)
  refine ⟨idx,hb,?_,?_⟩
  · intro i j k hi hj h
    exact le_antisymm (key_first (hc i j hi)) ((key_first (hc j k hj)).trans h.ge)
  · intro i j k hi hj h
    have he' : key (T.point (idx i).2) (idx i).1 = key (T.point (idx k).2) (idx k).1 :=
      congrArg (fun z : Fin D × ℕ => key z.2 z.1) h
    have hu := key_unique (le_antisymm (hc i j hi) ((hc j k hj).trans he'.ge))
    exact Prod.ext hu.2 hu.1

theorem construct (h : Replication n₀ n D P ξ) :
    ∃ G : Gadget n (m₀*D) P, G.D = D ∧ Nonempty (Copies T G) := by
  have hD : 4 ≤ D := by
    have hP : 7*P = 2*n₀ := by
      have hp := h.selectors
      unfold p t at hp
      exact_mod_cast (show (7 : ℚ)*P = 2*n₀ by linarith)
    have hn : 2 ≤ n₀ := by have := h.positive;omega
    rw [h.copies]
    exact Nat.pow_le_pow_left hn 2
  have hn : 0 < n := Nat.cast_pos (α := ℚ) |>.mp h.total_pos
  obtain ⟨idx,hb,hc,hd⟩ := T.ordered_index hn h.total
  let e : (Fin D × Fin m₀) ≃ Fin (m₀*D) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let rank (i : ℕ) := Gadget.label (e ((idx i).1,T.rank (idx i).2))
  have hfour : n = 4*(m₀*D) := by
    rw [h.total, T.size, Nat.mul_assoc]
  have hcopies : 7*(P*D) = 2*n := by
    have hp := h.selectors
    unfold p t at hp
    have hu : (7 : ℚ)*(P*D) = 2*(n₀*D) := by linarith [congrArg (fun x : ℚ => x*D) hp]
    rw [h.total]
    exact_mod_cast hu
  let G : Gadget n (m₀*D) P := {
    rank := rank
    D := D
    positive := hn
    four := hfour
    large := hD
    copies := hcopies
    first := fun _ _ => Nat.succ_pos _
    last := fun i _ => (e ((idx i).1,T.rank (idx i).2)).isLt }
  let tag : (Fin D × Fin m₀) ↪ Fin (n+1) :=
    ⟨fun z => ⟨Gadget.label (e z),by unfold Gadget.label;omega⟩,
      fun _ _ h' => e.injective (Gadget.label_inj (congrArg Fin.val h'))⟩
  exact ⟨G,rfl,⟨⟨idx,hb,tag,fun i hi => Fin.ext (G.cell_eq hi),hc,hd⟩⟩⟩

end Tests
end SAP.Lower
