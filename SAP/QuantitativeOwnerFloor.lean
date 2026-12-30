/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerCase

@[expose] public section

/-!
The floor release after deleting the first obstruction. All post-deletion minima below the nominal residual are on the far side of the common cut.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] {Q : Data ι} {i j k A B : ι} {d : Bool}
    {F G : Finset ι} {L : Line Q.X} {t : ℤ}
variable {c : Paint} {w : ℚ}

theorem floorTrace.up (h : Q.floorTrace G L t w k) (hg : G ⊆ F) :
    Q.floorTrace F L t w k := by
  obtain ⟨hl,u,A,hu,hp,he⟩ := h
  exact ⟨hl,u,A,hu,hp.up hg,he⟩

theorem tallTrace.up (h : Q.tallTrace G L t w A) (hg : G ⊆ F) :
    Q.tallTrace F L t w A := by
  obtain ⟨hl,u,k,hu,hp,he⟩ := h
  exact ⟨hl,u,k,hu,hp.up hg,he⟩

theorem Case.floor_order (h : Q.Case c i j B) (ho : Q.Order (Q.selected c) L i j B)
    (hg : G ⊆ Q.selected c) (hd : j ∉ G) (hk : k ∈ G) (hm : Q.X.Meet i k)
    (hh : β*Q.M (Q.selected c) i ≤ Q.h k) : Q.M G i ≤ Q.u k := by
  by_contra! hu
  rcases floor_end L hk (hg.trans (Q.sub c)) hm hu le_rfl with he|he
  · exact h.dist (hg hk) (fun eq => hd (eq ▸ hk)) (hu.le.trans (Q.M_le _ _)) hh
      (he.1.meet ho.left.1)
  · obtain ⟨hp,he⟩ := clash (Q.sub c) (he.up hg) ho.right hh
    have hp' : Q.PairAt G L.rev (L.rev.l i) B k :=
      ⟨hp.tall,hk,hp.pair,hp.large,hp.floor⟩
    exact he.not_ge ((max_le le_rfl ((mul_le_of_le_one_left h.pos.le
      (by norm_num [β] : β ≤ 1)).trans (Q.M_mono i hg))).trans (hp'.bounds (L.rev.left i)))

theorem Case.floor_release (h : Q.Case c i j B) (L : Line Q.X)
    (hg : G ⊆ Q.selected c) (hd : j ∉ G) (hk : k ∈ G) (hm : Q.X.Meet i k)
    (hh : β*Q.M (Q.selected c) i ≤ Q.h k) : Q.M G i ≤ Q.u k := by
  rcases h.order L with ho|ho <;> exact h.floor_order ho hg hd hk hm hh

theorem Case.cut (h : Q.Case c i j B) (ho : Q.Order (Q.selected c) L i j B)
    (hg : G ⊆ Q.selected c) (hd : j ∉ G) (hs : Q.M G i < Q.s i) :
    L.atTime i (L.r j) ∧ ∃ t A k, L.r j < t ∧ L.atTime i t ∧ Q.PairAt G L t A k ∧
      Q.r A - Q.h k = Q.M G i := by
  rcases Q.M_witness G i with he|⟨A,k,⟨hA,hk,hm,hn,hp⟩,he⟩
  · exact (hs.ne he).elim
  obtain ⟨t,hi,hl,hf⟩ := L.triple hm hn (Q.X.meet_symm hp.1)
  have ht : Q.PairAt G L t A k := ⟨hA,hk,hp,hl,hf⟩
  have he' : L.r j < t := lt_of_not_ge fun hu =>
    h.far ht hg (he.trans_lt hs).le (s_upper hA hm) hd ⟨ho.left.1.1.trans hi.1,hu⟩
  exact ⟨⟨ho.left.1.2,he'.le.trans hi.2⟩,t,A,k,he',hi,ht,he⟩

end Data
end
end SAP.Quantitative.Owner
