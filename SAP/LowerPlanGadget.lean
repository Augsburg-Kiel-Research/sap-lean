/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerPlan

@[expose] public section

/-! # The executable map from an occurrence plan to the integer gadget -/

namespace SAP.Lower.Plan
open Finset
variable {n m D P N : ℕ} {ξ : ℚ} (A : Plan n m) (h : Replication n N D P ξ)

def make : Gadget N (m*D) P where
  rank i :=
    let x := A.index (Nat.cast_pos (α := ℚ) |>.mp h.total_pos) h.total i
    Gadget.label (finProdFinEquiv (A.rank x.2,x.1))
  D := D
  positive := Nat.cast_pos (α := ℚ) |>.mp h.total_pos
  four := by rw [h.total,A.size,Nat.mul_assoc]
  large := by
    have hP : 7*P = 2*n := by
      have hp := h.selectors
      unfold p t at hp
      exact_mod_cast (show (7 : ℚ)*P = 2*n by linarith)
    have hn : 2 ≤ n := by have := h.positive;omega
    rw [h.copies]
    exact Nat.pow_le_pow_left hn 2
  copies := by
    have hp := h.selectors
    unfold p t at hp
    have hu : (7 : ℚ)*(P*D) = 2*(n*D) := by linarith [congrArg (fun x : ℚ => x*D) hp]
    rw [h.total]
    exact_mod_cast hu
  first := fun _ _ => Nat.succ_pos _
  last := fun i _ => (finProdFinEquiv (A.rank (A.index
    (Nat.cast_pos (α := ℚ) |>.mp h.total_pos) h.total i).2,
    (A.index (Nat.cast_pos (α := ℚ) |>.mp h.total_pos) h.total i).1)).isLt

variable {A} {T : Tests n m}

def Represents.copies (p : A.Represents T) : Copies T (A.make h) := by
  let G := A.make h
  have hn := G.positive
  have he := G.four
  let idx := A.index hn h.total
  let q := Equiv.prodCongr (Equiv.refl (Fin D)) p.cells
  let e : (Fin D × Fin m) ≃ Fin (m*D) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodCongr p.tests (Equiv.refl _)).trans finProdFinEquiv)
  let tag : (Fin D × Fin m) ↪ Fin (N+1) :=
    ⟨fun z => ⟨Gadget.label (e z),by unfold Gadget.label;omega⟩,
      fun _ _ h' => e.injective (Gadget.label_inj (congrArg Fin.val h'))⟩
  refine ⟨fun i => q (idx i),?_,tag,?_,?_,?_⟩
  · exact (Set.bijOn_univ.mpr q.bijective).comp (A.index_bij hn h.total)
  · intro i hi
    apply Fin.ext
    rw [Gadget.cell_eq _ hi]
    change Gadget.label (finProdFinEquiv (A.rank (idx i).2,(idx i).1)) =
      Gadget.label (finProdFinEquiv (p.tests (T.rank (p.cells (idx i).2)),(idx i).1))
    rw [p.ranks]
  · intro i j k hi hj hh
    have hm (a b) (ha : a ≤ b) := key_first (A.index_mono hn h.total a b ha)
    have hu := (p.points (idx i).2 (idx k).2).mpr hh
    exact (p.points _ _).mp (le_antisymm (hm i j hi) ((hm j k hj).trans hu.ge))
  · intro i j k hi hj hh
    have hu := (p.points (idx i).2 (idx k).2).mpr (congrArg Prod.snd hh)
    have hv : (idx i).1 = (idx k).1 := congrArg (fun z : Fin D × ℕ => z.1) hh
    have he' : key (A.point (idx i).2) (idx i).1 = key (A.point (idx k).2) (idx k).1 := by rw [hu,hv]
    have hm := key_unique (le_antisymm (A.index_mono hn h.total i j hi)
      ((A.index_mono hn h.total j k hj).trans he'.ge))
    exact Prod.ext hm.2 ((p.points _ _).mp hm.1)

theorem Represents.storage (p : A.Represents T) :
    let G := A.make h
    (T.Yes ξ → ∃ s, G.scaled.Feasible s ∧ (b+t-2*ξ)*N*profitScale ≤ G.scaled.value s) ∧
    (T.No ξ D → ∀ s, G.scaled.Feasible s → G.scaled.value s ≤ (b+f+2*ξ)*N*profitScale) := by
  intro G
  let C := p.copies h
  have hξ : 0 ≤ ξ := by
    by_contra! hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le (show (0 : ℚ) ≤ n by positivity)
    linarith [h.large]
  constructor
  · intro hy
    obtain ⟨R,hw⟩ := C.yes_runs h hy
    exact R.completeness h hw
  · intro hno s hs
    exact G.soundness h hξ C.batches C.batch_size (C.no_promise h hno) hs

end SAP.Lower.Plan
