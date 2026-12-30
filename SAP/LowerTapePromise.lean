/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeGadget

@[expose] public section

/-! # Gap promises for a storage instance and a rational threshold -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM

abbrev Query := Output × ℚ
def queryCode := encProd outputCode encRat

def Yes (ρ : ℚ) (q : Query) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : SAP.Instance ι), Restricted X ∧ Presents X q.1 ∧
    ∃ z, X.Feasible z ∧ ρ*q.2 < X.value z

def No (q : Query) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : SAP.Instance ι), Restricted X ∧ Presents X q.1 ∧
    ∀ z, X.Feasible z → X.value z ≤ q.2

section

variable {ι κ : Type} {X : SAP.Instance ι} {Y : SAP.Instance κ} {o : Output}

theorem Presents.matching (hx : Presents X o) (hy : Presents Y o) :
    X.capacity = Y.capacity ∧ ∃ e : ι ≃ κ, ∀ i, fields X i = fields Y (e i) := by
  obtain ⟨h,xs,h₁,h₂,h₃⟩ := hx
  obtain ⟨g,ys,g₁,g₂,g₃⟩ := hy
  let c : Cover (fields X) o.2 := ⟨xs,h₁,h₂,h₃.symm⟩
  let d : Cover (fields Y) o.2 := ⟨ys,g₁,g₂,g₃.symm⟩
  refine ⟨h.symm.trans g,c.addr.symm.trans d.addr,?_⟩
  intro i
  have he := (c.read (c.addr.symm i)).symm.trans (d.read (c.addr.symm i))
  rwa [Equiv.apply_symm_apply] at he

theorem Presents.transfer (hx : Presents X o) (hy : Presents Y o)
    {s : Finset ι} (hs : X.Feasible s) : ∃ t, Y.Feasible t ∧ Y.value t = X.value s := by
  obtain ⟨hc,e,he⟩ := hx.matching hy
  simp only [fields,Prod.mk.injEq] at he
  obtain ⟨y,h⟩ := hs
  refine ⟨s.map e.toEmbedding,⟨fun i => y (e.symm i),?_,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    simpa using h.bottom i hi
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    simpa [hc,(he i).2.2.1] using h.top i hi
  · intro a ha b hb hn hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    have hh : X.Meet i j := by
      simpa [DSA.Instance.Meet,(he i).1,(he j).1,(he i).2.1,(he j).2.1] using hm
    simpa [(he i).2.2.1,(he j).2.2.1] using h.sep i hi j hj (fun h => hn (congrArg e h)) hh
  · rw [SAP.Instance.value,Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => (he i).2.2.2.symm

end

theorem disjoint {q : Query} {ρ : ℚ} (hρ : 1 ≤ ρ) (hy : Yes ρ q) (hn : No q) : False := by
  obtain ⟨_,_,X,_,hx,s,hs,hv⟩ := hy
  obtain ⟨_,_,Y,_,hy,hu⟩ := hn
  obtain ⟨t,ht,he⟩ := hx.transfer hy hs
  have hq := (Y.value_nonneg t).trans (hu t ht)
  exact (not_lt.mpr (he.ge.trans ((hu t ht).trans (le_mul_of_one_le_left hq hρ)))) hv

end SAP.Lower.Tape
