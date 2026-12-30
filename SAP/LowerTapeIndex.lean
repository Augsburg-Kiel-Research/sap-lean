/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeLayout

@[expose] public section

/-! # The positions of occurrences after sorting by point and copy -/

namespace SAP.Lower.Tape.Layout
open Finset
noncomputable section

variable {n m D N : ℕ} {T : Tests n m} {xs : List Entry} (A : Layout T xs)
    (hn : 0 < N) (he : N = n*D)

theorem ordered_length (D : ℕ) (A : Layout T xs) : (ordered D xs).length = n*D := by
  rw [(A.sorted D).length,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]

def atPos (i : ℕ) : Fin (ordered D xs).length :=
  ⟨min (i-1) (N-1),by rw [ordered_length D A,← he];omega⟩

def idx (i : ℕ) : Fin D × Fin n := (A.sorted D).addr (A.atPos hn he i)

theorem bij : Set.BijOn (A.idx hn he) (↑(Icc 1 N) : Set ℕ) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _,?_,?_⟩
  · intro i hi j hj hij
    obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
    obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
    have hu := congrArg Fin.val ((A.sorted D).addr.injective hij)
    change min (i-1) (N-1) = min (j-1) (N-1) at hu
    omega
  · intro x _
    obtain ⟨i,rfl⟩ := (A.sorted D).addr.surjective x
    have hi := i.isLt
    have hl := ordered_length D A
    refine ⟨i.val+1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    exact congrArg (A.sorted D).addr (Fin.ext (by change min (i.val+1-1) (N-1) = i.val;omega))

theorem mono (i j : ℕ) (h : i ≤ j) :
    Plan.key (A.point (A.idx hn he i).2) (A.idx hn he i).1 ≤
    Plan.key (A.point (A.idx hn he j).2) (A.idx hn he j).1 := by
  have hp : (ordered D xs).Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort
      (fun a b c => by simp only [cmp,decide_eq_true_eq];exact le_trans)
      (fun a b => by simpa [cmp] using le_total a.1 b.1) _
  have hij : A.atPos hn he i ≤ A.atPos hn he j := by
    change min (i-1) (N-1) ≤ min (j-1) (N-1)
    omega
  change (A.record D ((A.sorted D).addr (A.atPos hn he i))).1 ≤
    (A.record D ((A.sorted D).addr (A.atPos hn he j))).1
  rcases hij.eq_or_lt with heq|hlt
  · rw [heq]
  · rw [←(A.sorted D).read,←(A.sorted D).read]
    exact of_decide_eq_true ((List.pairwise_iff_get.mp hp) _ _ hlt)

theorem ranks (i : Fin N) :
    ((ordered D xs).map Prod.snd).getD i.val 0 =
      Gadget.label (finProdFinEquiv (A.tags (T.rank (A.idx hn he (i.val+1)).2),
        (A.idx hn he (i.val+1)).1)) := by
  have hi : i.val < (ordered D xs).length := by rw [ordered_length D A,←he];exact i.isLt
  have hz : A.atPos hn he (i.val+1) = ⟨i.val,hi⟩ := Fin.ext
    (by change min (i.val+1-1) (N-1) = i.val;omega)
  simp only [List.getD,List.getElem?_eq_getElem (show i.val < ((ordered D xs).map Prod.snd).length by simpa using hi),Option.getD_some,List.getElem_map]
  change ((ordered D xs).get ⟨i.val,hi⟩).2 =
    (A.record D ((A.sorted D).addr (A.atPos hn he (i.val+1)))).2
  rw [hz,(A.sorted D).read]

end
end SAP.Lower.Tape.Layout
