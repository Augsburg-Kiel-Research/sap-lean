/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePathRead

@[expose] public section

/-!
# Witnesses embed a feasible placement in the table

Choose one attaining edge per task. Distinct tasks cannot choose the
same edge because their positive-height bodies would overlap there.
A real body always lies above every mark in its lifetime, in ceiling
coordinates. These facts imply the separator conditions.
-/
namespace SAP.Quantitative.Path
open Finset Cells
variable {ι E σ : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}

theorem Arc.side_of {i j : Arc σ} (he : i.top ≤ j.top)
    (hu : i.time + 1 = j.time → i.dst = j.src) (hv : j.time + 1 = i.time → j.dst = i.src)
    (hh : i.Meet j → i.top < j.top ∧ i.depth ≤ j.top ∧ ¬ j.Hits i.time) :
    i.Side j := by
  by_cases hm : i.Meet j
  · obtain ⟨hl,hd,hc⟩ := hh hm
    rcases lt_or_ge i.time j.first with ht | ht
    · exact Or.inr ⟨ht,he,fun _ => ⟨hl,hd⟩,hu⟩
    · exact Or.inl ⟨lt_of_not_ge (fun e => hc ⟨ht,e⟩),he,fun _ => ⟨hl,hd⟩,hv⟩
  · unfold Arc.Meet at hm
    by_cases h : i.first ≤ j.last
    · exact Or.inr ⟨i.right.trans_lt (lt_of_not_ge (fun e => hm ⟨h,e⟩)),
        he,fun e => (hm ⟨h,e⟩).elim,hu⟩
    · exact Or.inl ⟨(lt_of_not_ge h).trans_le i.left,he,fun e => (h e).elim,hv⟩

namespace Board
variable {B : Board T E σ} {p : Finset E} {s : Finset ι} {d : ι → ℚ}

structure Assigned (B : Board T E σ) (p : Finset E) (s : Finset ι) (d : ι → ℚ)
    (a : E → Option ι) : Prop where
  task : ∀ e ∈ p, ∀ i, a e = some i → i ∈ s ∧ B.Active i e ∧ B.limit e = d i
  all : ∀ i ∈ s, ∃ e ∈ p, a e = some i
  unique : ∀ e ∈ p, ∀ f ∈ p, ∀ i, a e = some i → a f = some i → e = f

theorem Witnessed.assign (h : B.Witnessed p s d) : ∃ a, Assigned B p s d a := by
  classical
  choose f hf using (fun i : s => h.witness i.val i.property)
  have hinj : Function.Injective f := by
    intro i j he
    obtain ⟨_,ia,ei⟩ := hf i
    obtain ⟨_,ja,ej⟩ := hf j
    rw [he] at ia ei
    have hm : X.Meet i.val j.val :=
      (meet_iff T _ _).mp ⟨ia.1.trans ja.2,ja.1.trans ia.2⟩
    apply Subtype.ext
    by_contra hn
    rcases h.sep _ i.property _ j.property hn hm with h | h <;>
      linarith only [h,ei,ej,X.pos i.val,X.pos j.val]
  let a (e : E) := if he : ∃ i, f i = e then some he.choose.val else none
  have ha (e : E) (i : ι) : a e = some i ↔ ∃ z, f z = e ∧ z.val = i := by
    unfold a
    split
    next he =>
      refine ⟨fun h => ⟨_,he.choose_spec,Option.some.inj h⟩,?_⟩
      rintro ⟨z,hz,rfl⟩
      rw [hinj (he.choose_spec.trans hz.symm)]
    next he =>
      exact ⟨fun h => (nomatch h),fun ⟨z,hz,_⟩ => (he ⟨z,hz⟩).elim⟩
  refine ⟨a,?_,?_,?_⟩
  · intro e _ i hh
    obtain ⟨z,rfl,rfl⟩ := (ha e i).mp hh
    exact ⟨z.property,(hf z).2⟩
  · intro i hi
    exact ⟨_,(hf ⟨i,hi⟩).1,(ha _ _).mpr ⟨⟨i,hi⟩,rfl,rfl⟩⟩
  · intro e _ g _ i hx hy
    obtain ⟨z,rfl,rfl⟩ := (ha e i).mp hx
    obtain ⟨t,rfl,ht⟩ := (ha g _).mp hy
    exact congrArg f (Subtype.ext ht.symm)

def pick (a : E → Option ι) (e : E) : Choice E ι := toLex (e,a e)

variable [LinearOrder ι] [Fintype ι] {a : E → Option ι} {e f : E}

theorem Assigned.mem (ha : Assigned B p s d a) (h : B.Witnessed p s d)
    (hp : B.Route p) (he : e ∈ p) : pick a e ∈ B.pool := by
  refine mem_pool.mpr ⟨hp.sub he,?_⟩
  intro i hi
  obtain ⟨hm,hc,hd⟩ := ha.task _ he i hi
  exact ⟨h.allowed i hm,hc,(h.height i hm).trans_eq hd.symm⟩

theorem Assigned.side (ha : Assigned B p s d a) (h : B.Witnessed p s d)
    (hp : B.Route p) (he : e ∈ p) (hf : f ∈ p) (ne : e ≠ f)
    (ht : (B.arc (pick a e)).top ≤ (B.arc (pick a f)).top) :
    (B.arc (pick a e)).Side (B.arc (pick a f)) := by
  have hn : B.slot e ≠ B.slot f := fun eq => ne (hp.inj he hf eq)
  apply Arc.side_of ht (hp.next _ he _ hf) (hp.next _ hf _ he)
  intro hm
  have mx := ha.mem h hp he
  have my := ha.mem h hp hf
  rcases hx : a e with _|i
  · obtain ⟨h₁,h₂,h₃⟩ := mark B (x := pick a e) hx
    rw [Arc.Meet,h₁,h₂] at hm
    rw [h₃] at ht
    rcases hy : a f with _|j
    · obtain ⟨k₁,k₂,_⟩ := mark B (x := pick a f) hy
      rw [k₁,k₂] at hm
      exact False.elim (hn (le_antisymm hm.1 hm.2))
    obtain ⟨hj,_,ej⟩ := ha.task _ hf _ hy
    obtain ⟨_,k₁,k₂,k₃⟩ := body my hy
    rw [k₁,k₂] at hm
    rw [k₃] at ht
    change B.limit e ≤ B.limit f - X.height j at ht
    exact False.elim (by linarith only [ht,ej,h.clear _ hj _ he hm.symm,X.pos j])
  obtain ⟨hi,_,ei⟩ := ha.task _ he _ hx
  obtain ⟨_,h₁,h₂,h₃⟩ := body mx hx
  rw [Arc.Meet,h₁,h₂] at hm
  rw [h₃] at ht ⊢
  rcases hy : a f with _|j
  · obtain ⟨k₁,k₂,k₃⟩ := mark B (x := pick a f) hy
    rw [k₁,k₂] at hm
    rw [k₃,Arc.Hits,k₁,k₂]
    have hc := ei.trans_le (h.clear _ hi _ hf hm)
    exact ⟨(sub_lt_self _ (X.pos i)).trans_le hc,hc,fun hh => hn (le_antisymm hh.2 hh.1)⟩
  obtain ⟨hj,_,ej⟩ := ha.task _ hf _ hy
  obtain ⟨_,k₁,k₂,k₃⟩ := body my hy
  rw [k₁,k₂] at hm
  rw [k₃] at ht ⊢
  change B.limit e - X.height i ≤ B.limit f - X.height j at ht
  have hne : i ≠ j := by rintro rfl; exact ne (ha.unique _ he _ hf _ hx hy)
  have sep := h.sep _ hi _ hj hne ((meet_iff T _ _).mp hm)
  have hd : B.limit e ≤ B.limit f - X.height j := by
    rcases sep with h' | h' <;> linarith only [h',ht,ei,ej,X.pos j]
  refine ⟨(sub_lt_self _ (X.pos i)).trans_le hd,hd,?_⟩
  rw [Arc.Hits,k₁,k₂]
  intro act
  linarith only [ej,hd,X.pos j,h.clear _ hj _ he act]

end Board
end SAP.Quantitative.Path
