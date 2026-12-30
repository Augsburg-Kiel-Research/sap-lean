/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOwnerLoad

@[expose] public section

/-!
The local floor competition bound includes the current request.
-/
namespace SAP.Quantitative.Owner
open Finset Price Tiny
open scoped Classical
noncomputable section

variable {ι : Type} [DecidableEq ι] {Q : Data ι} {c : Paint}
namespace Event
variable {E : Event Q c} {i j k A B : ι}

structure Near (E : Event Q c) (i j : ι) : Prop where
  meet : Q.X.Meet i j
  lo : E.target i ≤ 12*E.target j
  hi : E.target j ≤ 12*E.target i

theorem Near.same (h : E.Near i j) (hi : E.Large i) (hj : E.Large j)
    (hi' : i ∈ Q.hard c) (hj' : j ∈ Q.hard c) (L : Line Q.X)
    (ho : Q.Order (Q.selected c) L i (Q.origin c i) (Q.wall c i)) :
    Q.Order (Q.selected c) L j (Q.origin c j) (Q.wall c j) ∧
    Q.origin c i = Q.origin c j ∧ Q.wall c i = Q.wall c j := by
  let z := min (E.target i) (E.target j)
  have he := hi.region hi' (z := z) (min_le_left _ _) (by
    unfold z
    rcases le_total (E.target i) (E.target j) with hh|hh
    · rw [min_eq_left hh]
      linarith only [(E.bounds (Data.hard_case hi').small).1]
    rw [min_eq_right hh]
    exact h.lo)
  have hf := hj.region hj' (z := z) (min_le_right _ _) (by
    unfold z
    rcases le_total (E.target i) (E.target j) with hh|hh
    · rw [min_eq_left hh]
      exact h.hi
    rw [min_eq_right hh]
    linarith only [(E.bounds (Data.hard_case hj').small).1])
  have hc := Data.Links.of_meet L he.highEnd hf.highEnd h.meet
  have ho' := he.order hf ho hc
  exact ⟨ho',he.same hf ho ho' hc⟩

def localFloor (E : Event Q c) (i : ι) := E.Fall i ∧ E.Large i

theorem floor_competition (hi : E.localFloor i) (u : Finset ι)
    (hu : ∀ j ∈ u, E.localFloor j ∧ E.Near i j ∧ E.target j ≤ E.target i) :
    u.sum Q.X.height ≤ (25/24)*E.target i := by
  have hcase := Data.hard_case hi.1.1
  obtain ⟨L,ho⟩ : ∃ L, Q.Order (Q.selected c) L i (Q.origin c i) (Q.wall c i) := by
    rcases hcase.order E.L with ho|ho
    · exact ⟨_,ho⟩
    exact ⟨_,ho⟩
  let t := L.r (Q.origin c i)
  have cut (j : ι) (hj : j ∈ u) :
      L.atTime j t ∧ ∃ p > t, L.atTime j p ∧ Q.Probe L p (E.w j) := by
    obtain ⟨⟨hf,hh⟩,hm,_⟩ := hu j hj
    obtain ⟨ho',he,_⟩ := hm.same hi.2 hh hi.1.1 hf.1 L ho
    obtain ⟨ht,p,A,k,hp,hj',ha,he'⟩ :=
      (Data.hard_case hf.1).cut ho' E.sub hf.deleted (hh.small hf.1)
    unfold t
    rw [he]
    exact ⟨ht,p,hp,hj',(ha.probe E.floor).increase he'.le⟩
  have hs : u ⊆ Q.S := fun j hj => (Data.hard_case (hu j hj).1.1.1).small
  have hp := (E.bounds hcase.small).1
  rw [show (25/24)*E.target i = E.target i/24 + E.target i by ring]
  apply Data.split_load (by linarith only [hp]) hp.le hs (fun j hj => (cut j hj).1)
  intro j hj
  have hu' := (hu j hj).2.2
  rcases le_total (E.w j) (24*Q.M (Q.selected c) j) with h|h
  · obtain ⟨p,hp,hj,hq⟩ := (cut j hj).2
    exact .inr ⟨p,hp.le,hj,hq.increase ((min_eq_left h).symm.le.trans hu')⟩
  obtain ⟨p,hj,hq⟩ := Data.M_probe L (hs hj) (Q.sub c)
  have he : 24*Q.M (Q.selected c) j ≤ E.target i := (min_eq_right h).symm.le.trans hu'
  rcases le_total p t with ht|ht
  · exact .inl ⟨p,ht,hj,hq.increase (by linarith only [he])⟩
  exact .inr ⟨p,ht,hj,hq.increase (by linarith only [he,hp])⟩

end Event
end
end SAP.Quantitative.Owner
