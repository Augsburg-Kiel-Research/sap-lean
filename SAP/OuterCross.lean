/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterBusy

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Classes ι}
    {s : Bool → Finset (Place P.X)} {L : List (Place P.X)} {far : Bool}
    {p q i j : Place P.X} {x y : ℚ} (D : Rules P s L far)

variable (tag : ι ↪ Fin (Fintype.card ι)) {a b : Bool}

include D

theorem Rules.unique_bar (hp : p ∈ s a) (hq : q ∈ s b)
    (u : (label L tag far (p,a)).post.on x y)
    (v : (label L tag far (q,b)).post.on x y) :
    (p,a) = (q,b) := by
  by_contra ne
  have ht := D.ok hp hq ne
  have tm := distinct tag (D.clock _ (D.mem hp)) (D.clock _ (D.mem hq)) ht.1
  rw [D.label_post tag hp] at u
  rw [D.label_post tag hq] at v
  cases a <;> cases b <;> cases far <;>
    try exact tm ((single.mp u.1).trans (single.mp v.1).symm)
  · have h := v.1
    rw [← single.mp u.1] at h
    exact D.direct_bar tag hp hq h v.2 u.2
  · have h := u.1
    rw [← single.mp v.1] at h
    exact D.direct_bar tag hq hp h u.2 v.2
  · exact clear (D.mem hp) (D.mem hq) ht (x := x) (y := y) u v

theorem Rules.centers (hp : p ∈ s a) (hq : q ∈ s b)
    (hx : (Time.body P.X p.val.1).Has x) (hx' : (Time.body P.X q.val.1).Has x)
    (he : center p = center q) : (p,a) = (q,b) := by
  by_contra ne
  exact clear (D.mem hp) (D.mem hq) (D.ok hp hq ne) ⟨hx,middle _⟩ ⟨hx',he.symm ▸ middle _⟩

theorem Rules.lines (hf : far = true) (hp : p ∈ s true) (hq : q ∈ s true)
    (he : line p = line q) : center p = center q := by
  have hs := D.high hf hp
  have hs' := D.high hf hq
  have ht := hs.2.2.2.2.1
  have ht' := hs'.2.2.2.2.1
  have lb : height p < line p := by
    have le := hs.2.2.1
    unfold top at le
    linarith only [floor p,le,hs.2.2.2.1,positive p]
  have lb' : height q < line q := by
    have le := hs'.2.2.1
    unfold top at le
    linarith only [floor q,le,hs'.2.2.2.1,positive q]
  rcases gap (positive p) (positive q) (D.color p hp q hq) with h|h|h
  · unfold line at he
    linarith only [he,h]
  · linarith only [ht,h,lb',he,positive q]
  · linarith only [ht',h,lb,he,positive p]

end SAP.Outer
