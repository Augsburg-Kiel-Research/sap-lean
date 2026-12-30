/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerEnds

@[expose] public section

/-!
A difficult task has a fixed pair of obstructions. Their identities are fixed before the choice of direction and owner marks.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

namespace Data
variable {ι : Type} [DecidableEq ι] (Q : Data ι) (c : Paint)

def origin (i : ι) : ι :=
  if h : ∃ j, Q.threatens (Q.selected c) i j then h.choose else i
def wall (i : ι) : ι :=
  if h : ∃ B, Q.blocks (Q.selected c) i B then h.choose else i

structure Case (i j B : ι) : Prop where
  side : i ∈ Q.side Q.a
  low : Q.threatens (Q.selected c) i j
  high : Q.blocks (Q.selected c) i B
  thick : Q.s i ≤ 2^12*Q.h j

variable {Q c} {i j k A B : ι} {G F : Finset ι} {L : Line Q.X} {t : ℤ}

theorem hard_case (hi : i ∈ Q.hard c) : Q.Case c i (Q.origin c i) (Q.wall c i) := by
  obtain ⟨hc,⟨hj,hB⟩,hb⟩ := mem_filter.mp hi
  have hs := (mem_filter.mp hc).1
  unfold origin wall
  rw [dite_eq_left hj,dite_eq_left hB]
  exact ⟨hs,hj.choose_spec,hB.choose_spec,thick _ (boundsS (side_in hs)).1 (Q.X.pos _)
    (hb _ hj.choose_spec)⟩

namespace Case
theorem small (h : Q.Case c i j B) : i ∈ Q.S := side_in h.side

theorem pos (h : Q.Case c i j B) : 0 < Q.M (Q.selected c) i := M_pos h.small (Q.sub c)

theorem order (h : Q.Case c i j B) (L : Line Q.X) :
    Q.Order (Q.selected c) L i j B ∨ Q.Order (Q.selected c) L.rev i j B :=
  oriented L (Q.sub c) h.small h.low h.high

theorem dist (h : Q.Case c i j B) (hl : k ∈ Q.selected c) (hk : k ≠ j)
    (hv : Q.u k ≤ Q.s i) (hh : β*Q.M (Q.selected c) i ≤ Q.h k)
    (hm : Q.X.Meet k j) : False := by
  rcases le_total (Q.h k) (Q.h j) with he|he
  · exact h.low.2.2.2.not_ge
      (hh.trans (shorter (Q.sub c hl) (Q.sub c h.low.1) hk hm he))
  · have hu := separate h.low.1 hl hk.symm (Q.X.meet_symm hm) he
    unfold ρ at hu
    linarith only [hu,hv,h.thick,Q.X.pos j]

theorem far (h : Q.Case c i j B) (hp : Q.PairAt G L t A k) (hg : G ⊆ Q.selected c)
    (hu : Q.r A - Q.h k ≤ Q.s i) (hs : Q.s i ≤ Q.r A) (hn : j ∉ G) :
    ¬L.atTime j t := by
  intro hj
  have he : k ≠ j := fun e => hn (e ▸ hp.small)
  refine h.dist (hg hp.small) he ((u_le hp.tall hp.pair.1).trans hu) ?_ (hp.floor.meet hj)
  have ht := hp.pair.2
  unfold κ at ht
  unfold β
  linarith only [ht,hs,Q.M_le (Q.selected c) i,h.pos]

end Case

end Data
end
end SAP.Quantitative.Owner
