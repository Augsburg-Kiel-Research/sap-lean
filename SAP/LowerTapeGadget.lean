/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeIndex

@[expose] public section

/-! # The encoded occurrence list realizes a storage gadget -/

namespace SAP.Lower.Tape.Layout
open Finset Plan
noncomputable section

variable {n m D N P : ℕ} {ξ : ℚ} {T : Tests n m} {xs : List Entry} (A : Layout T xs)
    (h : Replication n N D P ξ)

def make : Gadget N (m*D) P :=
  let Z := (Plan.mk T.point T.rank T.size).make h
  let loc := A.idx Z.positive h.total
  { Z with
    rank := fun i => (A.record D (loc i)).2
    first := fun _ _ => Nat.succ_pos _
    last := fun i _ => (finProdFinEquiv (A.tags (T.rank (loc i).2),(loc i).1)).isLt }

def copies : Copies T (A.make h) := by
  let G := A.make h
  have hn := G.positive
  have he := G.four
  let loc := A.idx hn h.total
  let e : (Fin D × Fin m) ≃ Fin (m*D) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodCongr A.tags (Equiv.refl _)).trans finProdFinEquiv)
  let tag : (Fin D × Fin m) ↪ Fin (N+1) :=
    ⟨fun z => ⟨Gadget.label (e z),by unfold Gadget.label;omega⟩,
      fun _ _ h' => e.injective (Gadget.label_inj (congrArg Fin.val h'))⟩
  refine ⟨loc,A.bij hn h.total,tag,?_,?_,?_⟩
  · intro i hi
    apply Fin.ext
    rw [Gadget.cell_eq _ hi]
    rfl
  · intro i j k hi hj hh
    have hm (a b) (ha : a ≤ b) := key_first (A.mono hn h.total a b ha)
    have hu := (A.same (loc i).2 (loc k).2).mpr hh
    exact (A.same _ _).mp (le_antisymm (hm i j hi) ((hm j k hj).trans hu.ge))
  · intro i j k hi hj hh
    have hu := (A.same (loc i).2 (loc k).2).mpr (congrArg Prod.snd hh)
    have hv : (loc i).1 = (loc k).1 := congrArg (fun z : Fin D × ℕ => z.1) hh
    have he' : key (A.point (loc i).2) (loc i).1 = key (A.point (loc k).2) (loc k).1 := by rw [hu,hv]
    have hm := key_unique (le_antisymm (A.mono hn h.total i j hi)
      ((A.mono hn h.total j k hj).trans he'.ge))
    exact Prod.ext hm.2 ((A.same _ _).mp hm.1)

theorem rows :
    Presents (A.make h).scaled (output (N,m*D,P,D,(ordered D xs).map Prod.snd)) :=
  presents (A.make h) (A.ranks (A.make h).positive h.total)

theorem limits (hξ : 0 ≤ ξ) :
    let G := A.make h
    (T.Yes ξ → ∃ s, G.scaled.Feasible s ∧ (b+t-2*ξ)*N*profitScale ≤ G.scaled.value s) ∧
    (T.No ξ D → ∀ s, G.scaled.Feasible s → G.scaled.value s ≤ (b+f+2*ξ)*N*profitScale) := by
  intro G
  let C := A.copies h
  constructor
  · intro hy
    obtain ⟨R,hw⟩ := C.yes_runs h hy
    exact R.completeness h hw
  · intro hno s hs
    exact G.soundness h hξ C.batches C.batch_size (C.no_promise h hno) hs

end
end SAP.Lower.Tape.Layout
