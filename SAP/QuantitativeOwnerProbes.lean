/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerIntervals
public import SAP.OwnerPeak

@[expose] public section

/-!
Load bounds witnessed by a slot inside the lifetime of a request.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {z : ℚ} {u : Finset ι}

def Probe (Q : Data ι) (L : Line Q.X) (t : ℤ) (z : ℚ) : Prop :=
  ∀ u : Finset ι, u ⊆ Q.S → (∀ i ∈ u, L.atTime i t) → u.sum Q.X.height ≤ z

theorem Probe.increase (h : Q.Probe L t z) {w : ℚ} (hw : z ≤ w) :
    Q.Probe L t w := fun u hu ht => (h u hu ht).trans hw

theorem Probe.flip (h : Q.Probe L t z) : Q.Probe L.rev (-t) z :=
  fun u hu ht => h u hu (fun i hi => (L.reverse i t).mp (ht _ hi))

theorem total_at (h : u ⊆ Q.P.s) (hl : ∀ i ∈ u, L.atTime i t) :
    u.sum Q.X.height ≤ Q.X.capacity := by
  obtain ⟨p,hp⟩ := L.actual hl
  exact slot_volume Q.hy h hp Q.X.cap_pos.le (bottom := 0)
    (fun _ hi => Q.hy.bottom _ (h hi))
    (fun _ hi => by rw [zero_add]; exact Q.hy.top _ (h hi))

theorem single_probe (ha : A ∈ Q.H) (ht : L.atTime A t) : Q.Probe L t (Q.r A) := by
  intro u hu hi
  have hn : A ∉ u := fun h => Classes.distinct
    (mem_filter.mp (mem_filter.mp (propsS (hu h)).2.1).1).1 (propsH ha).1 rfl
  have he := total_at (Q := Q) (u := insert A u)
    (insert_subset (propsH ha).2.1 (fun _ h => (propsS (hu h)).2.2.1))
    (L := L) (t := t) (by
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact ht
      exact hi _ h)
  rw [sum_insert hn] at he
  exact le_sub_iff_add_le'.mpr he

theorem PairAt.probe (h : Q.PairAt F L t A j) (hf : F ⊆ Q.floor) :
    Q.Probe L t (Q.r A-Q.h j) := by
  intro u hu hi
  have hj := (propsF (hf h.small)).1
  have sub : insert A (insert j u) ⊆ Q.P.s := insert_subset (propsH h.tall).2.1
    (insert_subset (propsJ hj).2.2 (fun _ he => (propsS (hu he)).2.2.1))
  have he := total_at (Q := Q) sub (L := L) (t := t) (by
    intro i he
    rcases mem_insert.mp he with rfl|he
    · exact h.large
    rcases mem_insert.mp he with rfl|he
    · exact h.floor
    exact hi _ he)
  have ho : j ∉ u := fun h' => Outer.not_joint (propsS (hu h')).1 (propsJ hj).1
  have hn : A ∉ insert j u := by
    intro h'
    have H : A ∈ Q.P.near := by
      rcases mem_insert.mp h' with e|e
      · rw [e]; exact (propsJ hj).2.1
      · exact (propsS (hu e)).2.1
    exact Classes.distinct (mem_filter.mp (mem_filter.mp H).1).1 (propsH h.tall).1 rfl
  rw [sum_insert hn,sum_insert ho] at he
  exact le_sub_iff_add_le'.mpr (le_sub_iff_add_le'.mpr he)

theorem M_probe (L : Line Q.X) (hi : i ∈ Q.S) (hf : F ⊆ Q.floor) :
    ∃ t, L.atTime i t ∧ Q.Probe L t (Q.M F i) := by
  rcases Q.M_witness F i with e|⟨A,j,⟨ha,hj,hm,hn,hp⟩,e⟩
  · obtain ⟨A,ha,hm,he⟩ := attainedS hi
    obtain ⟨t,hi,ht⟩ := L.common hm
    exact ⟨t,hi,(single_probe ha ht).increase (he.trans e.symm).le⟩
  obtain ⟨t,hi,ha',hj'⟩ := L.triple hm hn (Q.X.meet_symm hp.1)
  have h : Q.PairAt F L t A j := ⟨ha,hj,hp,ha',hj'⟩
  exact ⟨t,hi,(h.probe hf).increase e.le⟩

end Data
end
end SAP.Quantitative.Owner
