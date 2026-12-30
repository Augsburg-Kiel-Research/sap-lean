/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterUnique

@[expose] public section

/-! The horizontal fragment lies above its own body, and below the
center of any task responsible for its presence. -/
namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

open scoped Classical

variable {iso : Finset (Bands.Segment (Place P.X))} {v : Span}

theorem nested {α : Type} (B : Bands α) (j : α) (h : (B.eligible j).Nonempty) :
    B.horizontal (B.owner j h) (B.time j).lo ∈ B.pay j := by
  apply mem_insert_of_mem
  apply mem_union_right
  simp [Bands.nested,h]

include D

theorem Rules.comparable (hf : far = true)
    (safe : (system (s true) far).avoids iso false x v)
    (hi : i ∈ s true) (hj : j ∈ s true)
    (pi : (system (s true) far).pay i ⊆ iso)
    (pj : (system (s true) far).pay j ⊆ iso)
    (li : (Time.body P.X i.val.1).Has x) (lj : (Time.body P.X j.val.1).Has x)
    (ci : v.Has (center i)) (cj : v.Has (center j)) :
    height j < (system (s true) far).A * height i := by
  let B := system (s true) far
  have si : i ∈ B.small := by simp [B,system,hf,hi]
  have sj : j ∈ B.small := by simp [B,system,hf,hj]
  by_contra! h
  have hij : B.big i j := ⟨si,sj,rfl,h⟩
  have hj' : height j ≤ center j := (D.high hf hj).2.1
  have hcut : B.ctr i < center j := by
    have hh : 2*B.ctr i < height j := D.geometry.order hij
    linarith only [hh,hj',positive j]
  have a : B.Hit iso false x v i := by
    obtain ⟨_,_,htu,hlo,_⟩ := D.high hf hi
    have he : center i ≤ line i := by
      unfold center
      unfold top at htu
      linarith only [htu,hlo,positive i,floor i]
    exact ⟨si,rfl,pi,li,ci.1.trans he,hcut.le.trans cj.2⟩
  have H := Span.endpoint_or_contains a.live (show (B.time j).Has x from lj)
    (a.endpoint hij lj safe (.inl rfl)) (a.endpoint hij lj safe (.inr rfl))
  have hi : i ∈ B.eligible j := mem_filter.mpr ⟨a.small,hij,H.1.le,H.2.le⟩
  have hn : (B.eligible j).Nonempty := ⟨i,hi⟩
  let k := B.owner j hn
  obtain ⟨⟨hk,hc⟩,hmax⟩ := B.owner_spec hn
  have hc' : B.ctr k ≤ center j := by
    have hh : 2*B.ctr k < height j := D.geometry.order hk
    linarith only [hh,hj',positive j]
  have cut : v.Has (B.ctr k) :=
    ⟨a.crossed.1.trans (hmax _ hi),hc'.trans cj.2⟩
  have paid := nested B j hn
  exact safe _ _ (pj paid) rfl
    (B.across hk (hc.inside (B.time j).left) (B.time j).left (hc.inside lj) lj) cut

end SAP.Outer
