/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerLists
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Explicit storage construction for lists with arbitrary enumerations

The plan stores the two columns which have to be computed for each
occurrence. Its point numbers and test numbers can differ from the
enumeration used for the probabilistic analysis.
-/

namespace SAP.Lower
open Finset

structure Plan (n m : ℕ) where
  point : Fin n → ℕ
  rank : Fin n → Fin m
  size : n = 4*m

namespace Plan

variable {n m D N : ℕ}

structure Represents (A : Plan n m) (T : Tests n m) where
  cells : Fin n ≃ Fin n
  tests : Fin m ≃ Fin m
  points : ∀ i j, A.point i = A.point j ↔ T.point (cells i) = T.point (cells j)
  ranks : ∀ i, A.rank i = tests (T.rank (cells i))

def pad (A : Plan n m) (k : ℕ) : Plan (k*n) (k*m) where
  point i := A.point (finProdFinEquiv.symm i).2
  rank i := finProdFinEquiv ((finProdFinEquiv.symm i).1,A.rank (finProdFinEquiv.symm i).2)
  size := by rw [A.size];ring

noncomputable def Represents.pad {A : Plan n m} {T : Tests n m} (h : A.Represents T) (k : ℕ) :
    (A.pad k).Represents (T.pad k) where
  cells := finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) h.cells).trans (Tests.index k n).symm)
  tests := (Tests.index k m).trans ((Equiv.prodCongr (Equiv.refl _) h.tests).trans finProdFinEquiv)
  points i j := by simp [Plan.pad,Tests.pad,h.points]
  ranks i := by simp [Plan.pad,Tests.pad,h.ranks]

def key {k : ℕ} (a : ℕ) (b : Fin k) := a*k+b.val

theorem key_first {k a c : ℕ} {b d : Fin k} (h : key a b ≤ key c d) : a ≤ c := by
  by_contra! h'
  have hu := Nat.mul_le_mul_right k h'
  rw [Nat.succ_mul] at hu
  unfold key at h
  omega

theorem key_unique {k a c : ℕ} {b d : Fin k} (h : key a b = key c d) :
    a = c ∧ b = d := by
  have he := le_antisymm (key_first h.le) (key_first h.ge)
  subst c
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩

variable (A : Plan n m)

def code (x : Fin D × Fin n) := key (key (A.point x.2) x.1) x.2

theorem code_inj : Function.Injective (A.code (D := D)) := by
  intro x y he
  obtain ⟨ht,hi⟩ := key_unique he
  exact Prod.ext (key_unique ht).2 hi

structure Tagged (D n : ℕ) where
  val : Fin D × Fin n

def pairs : Tagged D n ≃ Fin D × Fin n :=
  ⟨Tagged.val,Tagged.mk,fun _ => rfl,fun _ => rfl⟩

instance : Fintype (Tagged D n) := Fintype.ofEquiv _ pairs.symm

@[instance_reducible] def tagOrder (D : ℕ) : LinearOrder (Tagged D n) :=
  LinearOrder.lift' (fun x => A.code x.val) (fun _ _ h => pairs.injective (A.code_inj h))

theorem tagSize (D n : ℕ) : Fintype.card (Tagged D n) = n*D := by
  rw [Fintype.card_congr pairs];simp [Nat.mul_comm]

def sort (D : ℕ) : Fin (n*D) ≃ Fin D × Fin n :=
  let _ := A.tagOrder D
  (Fintype.orderIsoFinOfCardEq (Tagged D n) (tagSize D n)).toEquiv.trans pairs

theorem sort_mono (D : ℕ) {i j : Fin (n*D)} (h : i ≤ j) :
    A.code (A.sort D i) ≤ A.code (A.sort D j) := by
  let _ := A.tagOrder D
  have he := (Fintype.orderIsoFinOfCardEq (Tagged D n) (tagSize D n)).monotone h
  exact he

def index (hn : 0 < N) (he : N = n*D) (i : ℕ) : Fin D × Fin n :=
  A.sort D ⟨min (i-1) (N-1),by omega⟩

theorem index_mono (hn : 0 < N) (he : N = n*D) (i j : ℕ) (h : i ≤ j) :
    key (A.point (A.index hn he i).2) (A.index hn he i).1 ≤
    key (A.point (A.index hn he j).2) (A.index hn he j).1 := by
  refine key_first (A.sort_mono D ?_)
  change min (i-1) (N-1) ≤ min (j-1) (N-1)
  omega

theorem index_bij (hn : 0 < N) (he : N = n*D) :
    Set.BijOn (A.index hn he) (↑(Icc 1 N) : Set ℕ) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _,?_,?_⟩
  · intro i hi j hj hij
    obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
    obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
    have hu := congrArg Fin.val ((A.sort D).injective hij)
    change min (i-1) (N-1) = min (j-1) (N-1) at hu
    omega
  · intro x _
    obtain ⟨i,rfl⟩ := (A.sort D).surjective x
    refine ⟨i.val+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    exact congrArg (A.sort D) (Fin.ext (by change min (i.val+1-1) (N-1) = i.val;omega))

end Plan
end SAP.Lower
