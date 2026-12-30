/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerCounting

@[expose] public section

/-! # The four counting slots and the intermediate cuts in a real placement -/

namespace SAP.Lower.Gadget
open Finset

variable {n m P : ℕ}

def mask (g h a z : ℕ → Bool) (e l : Bool) : Job n m P → Bool
  | .g i => g (label i)
  | .h i => h (label i)
  | .a i => a (label i)
  | .reward k _ => z (label k)
  | .early _ => e
  | .late _ => l
  | _ => false

theorem picks_filter {α : Type} [Fintype α] (s : Finset (Job n m P))
    (p : Job n m P → Bool) (j : α → Job n m P) :
    picks (s.filter fun i => p i) j = (picks s j).filter fun i => p (j i) := by
  ext i; simp [picks]

theorem labels_filter (s : Finset (Job n m P)) (p : Job n m P → Bool)
    (j : Fin n → Job n m P) (f : ℕ → Bool) (hf : ∀ i, p (j i) = f (label i)) :
    labels (s.filter fun i => p i) j = (labels s j).filter fun i => f i := by
  simp only [labels,picks_filter,filter_image,hf]

namespace Positioned

variable {G : Gadget n m P} (A : Positioned G) (a : A.cuts)

noncomputable def gs := labels (A.localJobs a) .g
noncomputable def hs := labels (A.localJobs a) .h
noncomputable def as_ := labels (A.localJobs a) .a
noncomputable def zs := rewards (A.localJobs a)
noncomputable def early := (picks (A.localJobs a) .early).card
noncomputable def late := (picks (A.localJobs a) .late).card

theorem slot {g h v z : ℕ → Bool} {e l : Bool} (k : ℕ)
    (hk : ∀ j, mask g h v z e l j = true → start j ≤ k ∧ k < G.stop j) :
    let gs := (A.gs a).filter fun i => g i
    let hs := (A.hs a).filter fun i => h i
    let as_ := (A.as_ a).filter fun i => v i
    let zs := (A.zs a).filter fun i => z (label i.1)
    let ne := if e then A.early a else 0
    let nl := if l then A.late a else 0
    gs.card+hs.card+as_.card+zs.card+ne*G.D+nl*G.D ≤ 2*(A.cells a).card ∧
    gs.sum (initial n)+hs.sum (initial n)+as_.sum (replacement n G.rank)+
      (∑ i ∈ zs, payHeight n (label i.1))+ne*(G.D : ℚ)+nl*(G.D : ℚ) ≤ gapWidth n (A.cells a) := by
  let p := @mask n m P g h v z e l
  let s := A.localJobs a
  have hh (j) (hj : j ∈ s.filter fun i => p i) : useful j = true :=
    (A.elig a (mem_filter.mp hj).1).2
  have hv := A.volume a (filter_subset (fun j => p j = true) s) k
    (fun j hj => hk j (mem_filter.mp hj).2)
  rw [G.sum_amount hh,G.sum_height hh,labels_filter s p .g g (fun _ => rfl),
    labels_filter s p .h h (fun _ => rfl), labels_filter s p .a v (fun _ => rfl)] at hv
  have hz : rewards (s.filter fun i => p i) = (A.zs a).filter fun i => z (label i.1) :=
    picks_filter _ _ _
  have he : (picks (s.filter fun i => p i) .early).card = if e then A.early a else 0 := by
    rw [picks_filter]
    change ((picks s .early).filter fun _ => e = true).card = _
    cases e <;> simp [early,s]
  have hl : (picks (s.filter fun i => p i) .late).card = if l then A.late a else 0 := by
    rw [picks_filter]
    change ((picks s .late).filter fun _ => l = true).card = _
    cases l <;> simp [late,s]
  rw [hz,he,hl] at hv
  exact hv

theorem at_zero :
    (A.gs a).card+(A.hs a).card ≤ 2*(A.cells a).card ∧
    (A.gs a).sum (initial n)+(A.hs a).sum (initial n) ≤ gapWidth n (A.cells a) := by
  have hn := G.positive
  have h := A.slot a (g := fun _ => true) (h := fun _ => true) (v := fun _ => false)
    (z := fun _ => false) (e := false) (l := false) (2*n) (by
      intro j hj; cases j <;> simp only [mask] at hj <;>
        first | contradiction | (simp only [start,stop];omega))
  simpa using h

theorem at_one :
    (A.as_ a).card+(A.hs a).card ≤ 2*(A.cells a).card := by
  have h := A.slot a (g := fun _ => false) (h := fun _ => true) (v := fun _ => true)
    (z := fun _ => false) (e := false) (l := false) (3*n) (by
      intro j hj; cases j with
      | h i =>
          have := G.first (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
          simp only [start,stop];omega
      | _ => simp only [mask] at hj; first | contradiction | (simp only [start,stop];omega))
  simpa [add_comm] using h.1

theorem at_R :
    (A.as_ a).card+(A.zs a).card+A.early a*G.D ≤ 2*(A.cells a).card ∧
    (A.as_ a).sum (replacement n G.rank)+(∑ i ∈ A.zs a, payHeight n (label i.1))+
      A.early a*(G.D : ℚ) ≤ gapWidth n (A.cells a) := by
  have h := A.slot a (g := fun _ => false) (h := fun _ => false) (v := fun _ => true)
    (z := fun _ => true) (e := true) (l := false) (3*n+m) (by
      intro j hj; cases j <;> simp only [mask] at hj <;>
        first | contradiction | (simp only [start,stop];omega))
  simpa using h

theorem at_T : (A.early a+A.late a)*G.D ≤ 2*(A.cells a).card := by
  have h := A.slot a (g := fun _ => false) (h := fun _ => false) (v := fun _ => false)
    (z := fun _ => false) (e := true) (l := true) (3*n+m+1) (by
      intro j hj; cases j <;> simp only [mask] at hj <;>
        first | contradiction | (simp only [start,stop];omega))
  simpa [add_mul] using h.1

theorem at_prior :
    ((A.gs a).filter fun i => a.val+1 ≤ i).card + (A.hs a).card +
      ((A.as_ a).filter fun i => i < a.val+1).card ≤ 2*(A.cells a).card := by
  have ha := A.cut_lt a
  have h := A.slot a (g := fun i => decide (a.val+1 ≤ i)) (h := fun _ => true)
    (v := fun i => decide (i < a.val+1)) (z := fun _ => false) (e := false) (l := false)
    (2*n+a.val) (by
      intro j hj; cases j <;> simp [mask,label] at hj <;>
        (simp only [start,stop];omega))
  simpa using h.1

theorem at_clock (k : ℕ) :
    (A.as_ a).card+((A.hs a).card-before (A.hs a) G.rank k)+
      before (A.zs a) (fun i => label i.1) k ≤ 2*(A.cells a).card := by
  have h := A.slot a (g := fun _ => false) (h := fun i => decide (k ≤ G.rank i))
    (v := fun _ => true) (z := fun i => decide (i < k)) (e := false) (l := false)
    (3*n+min m (k-1)) (by
      intro j hj; cases j with
      | h i =>
          have := G.first (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
          simp [mask,label] at hj
          have hh := of_decide_eq_true hj; simp only [start,stop];omega
      | reward k' i =>
          simp [mask,label] at hj
          have hh := of_decide_eq_true hj
          simp only [start,stop];omega
      | _ => simp only [mask] at hj; first | contradiction | (simp only [start,stop];omega))
  have hs := card_filter_add_card_filter_not (s := A.hs a) (fun i => G.rank i < k)
  simp only [not_lt] at hs
  have he : (A.hs a).card-before (A.hs a) G.rank k =
      ((A.hs a).filter fun i => k ≤ G.rank i).card := by unfold before;omega
  rw [he,add_comm (A.as_ a).card]
  simpa [before] using h.1

end Positioned
end SAP.Lower.Gadget
