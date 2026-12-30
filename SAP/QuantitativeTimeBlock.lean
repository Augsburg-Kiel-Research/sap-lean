/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeAssemble

@[expose] public section

/-!
# Reading availability from the first blocked edge

Every relevant task meets a prefix on each side. Its point query
therefore needs to inspect only the first unconsumed edge.
-/
namespace SAP.Quantitative.Trim
open Finset Tile Rows
variable {E : Type}

theorem Tape.reading (D : Tape E) (es : List E) (z : ℚ) (hits : E → Prop)
    (h : es.Pairwise fun i j => hits j → hits i) :
    (∀ e ∈ D.see none es z, ¬ hits e) ↔ ∀ e ∈ es, hits e → D.limit e ≤ z := by
  induction es with
  | nil => simp [Tape.see,Tape.state]
  | cons i es ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp h
    by_cases hz : D.limit i ≤ z
    · simpa [Tape.see,hz] using ih hr
    · have he : D.see none (i::es) z = some i := by simp [Tape.see,Tape.state,hz]
      rw [he]
      constructor
      · intro hh j hj hj'
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (hh _ rfl hj').elim
        · exact (hh _ rfl (hl _ hj hj')).elim
      · intro hh j hj hj'
        have : i = j := Option.mem_some_iff.mp hj
        subst j
        exact hz (hh _ List.mem_cons_self hj')

namespace Time
variable {ι : Type} [LinearOrder ι] {X : Instance ι}
    {s d : State ι} {es : List (Tile ι)} {i : ι}

theorem ordered (h : (course X).Journey s d es) (he : ∀ t ∈ es, Sound X t) :
    (∀ t ∈ es, s.1 ≤ t.l ∧ t.r ≤ d.1) ∧ s.1 ≤ d.1 ∧ es.Pairwise (fun i j => i.r ≤ j.l) := by
  induction h with
  | stay => exact ⟨by simp,le_rfl,by simp⟩
  | @next t a b xs ht h ih =>
    obtain ⟨hm,hs,hp⟩ := ih (fun e h => he _ (List.mem_cons_of_mem _ h))
    have hu := (he _ List.mem_cons_self).lt.le
    have hl : a.1 = t.l := (congrArg Prod.fst ht).symm
    refine ⟨?_,hl.le.trans (hu.trans hs),List.pairwise_cons.mpr ⟨fun _ h => (hm _ h).1,hp⟩⟩
    intro e hh
    rcases List.mem_cons.mp hh with rfl|hh
    · exact ⟨hl.le,hs⟩
    · exact ⟨hl.le.trans (hu.trans (hm _ hh).1),(hm _ hh).2⟩

theorem hit_left (h : (course X).back.Journey s d es) (he : ∀ t ∈ es, Sound X t)
    (hi : s.1 < X.stop i) : es.Pairwise (fun u v => meets X i v → meets X i u) := by
  have hh : (course X).Journey d s es.reverse := h.reverse
  obtain ⟨hm,_,hp⟩ := ordered hh (fun e h => he _ (List.mem_reverse.mp h))
  apply (List.pairwise_reverse (l := es) (R := fun u v => meets X i u → meets X i v)).mp
  refine List.Pairwise.imp_of_mem ?_ hp
  intro u v _ hv hu hm'
  have hv' := he v (List.mem_reverse.mp hv)
  exact ⟨hm'.1.trans (hu.trans_lt hv'.lt),hv'.lt.trans_le ((hm _ hv).2.trans hi.le)⟩

theorem hit_right (h : (course X).Journey s d es) (he : ∀ t ∈ es, Sound X t)
    (hi : X.start i ≤ s.1) : es.Pairwise (fun u v => meets X i v → meets X i u) := by
  obtain ⟨hm,_,hp⟩ := ordered h he
  refine List.Pairwise.imp_of_mem ?_ hp
  intro u v hu _ hv hm'
  have hh := he u hu
  exact ⟨hi.trans_lt ((hm _ hu).1.trans_lt hh.lt),hh.lt.trans_le (hv.trans hm'.2.le)⟩

end Time
end SAP.Quantitative.Trim
