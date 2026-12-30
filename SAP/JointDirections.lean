/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Basic

@[expose] public section

/-! A combinatorial form of the six visibility classes. Each bad
neighbor has a direction in space and a side in time. -/
namespace SAP.Joint
open Finset
variable {ι : Type}

structure Trace (ι : Type) where
  bad : Bool → ι → ι → Prop
  left : ι → ι → Bool

namespace Trace
open scoped Classical
noncomputable section

variable (R : Trace ι) (V : Finset ι)

def clear (U : Finset ι) (d : Bool) (i : ι) := ∀ j ∈ U, ¬R.bad d i j

def alone (d : Bool) := V.filter (R.clear V d)

def forks (a : Bool) := V.filter fun i =>
  (∀ j ∈ V, R.bad false i j → R.left i j = a) ∧
  (∀ j ∈ V, R.bad true i j → R.left i j = !a)

def top (a : Bool) := (R.forks V a).filter (R.clear (R.forks V a) true)
def bot (a : Bool) := (R.forks V a).filter (fun i => ¬R.clear (R.forks V a) true i)

structure Ordered : Prop where
  opposite : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, R.bad false i j → R.bad true i k →
    R.left i k = !R.left i j
  chain : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, R.bad false i j → R.bad true j k →
    R.left j k = !R.left i j → R.bad false i k ∧ R.left i k = !R.left i j

variable {R V} {i j k : ι} {a : Bool} (h : R.Ordered V)

theorem sub (R : Trace ι) (V : Finset ι) (a : Bool) : R.forks V a ⊆ V := filter_subset _ _

include h in
theorem Ordered.cover (hi : i ∈ V) :
    i ∈ R.alone V false ∨ i ∈ R.alone V true ∨ i ∈ R.forks V false ∨ i ∈ R.forks V true := by
  by_cases hl : R.clear V false i
  · exact .inl (mem_filter.mpr ⟨hi,hl⟩)
  by_cases hu : R.clear V true i
  · exact .inr (.inl (mem_filter.mpr ⟨hi,hu⟩))
  unfold clear at hl hu
  push Not at hl hu
  obtain ⟨j,hj,hij⟩ := hl
  obtain ⟨k,hk,hik⟩ := hu
  have hf : i ∈ R.forks V (R.left i j) := by
    refine mem_filter.mpr ⟨hi,?_,fun l hl hil => h.opposite i hi j hj l hl hij hil⟩
    intro l hl hil
    have e := (h.opposite i hi l hl k hk hil hik).symm.trans (h.opposite i hi j hj k hk hij hik)
    simpa using e
  apply Or.inr
  apply Or.inr
  cases e : R.left i j
  · exact .inl (e ▸ hf)
  · exact .inr (e ▸ hf)

include h in
theorem Ordered.down (hi : i ∈ R.bot V a) : R.clear (R.bot V a) false i := by
  intro j hj hij
  have fi := (mem_filter.mp hi).1
  obtain ⟨fj,hj'⟩ := mem_filter.mp hj
  unfold clear at hj'
  push Not at hj'
  obtain ⟨k,fk,hjk⟩ := hj'
  have left := (mem_filter.mp fi).2.1 j (R.sub V a fj) hij
  have right := (mem_filter.mp fj).2.2 k (R.sub V a fk) hjk
  obtain ⟨hik,he⟩ := h.chain _ (R.sub V a fi) _ (R.sub V a fj) _ (R.sub V a fk)
    hij hjk (by rw [left,right])
  rw [left,(mem_filter.mp fi).2.1 k (R.sub V a fk) hik] at he
  cases a <;> contradiction

end
end Trace
end SAP.Joint
