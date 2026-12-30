/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.VerticalBound

@[expose] public section

namespace SAP.Contact.Drawing
open Dissection Finset
open scoped Classical

inductive Wall where
  | horizontal (y : ℚ) (v : Span)
  | vertical (x : ℚ) (v : Span)

def Wall.on : Wall → ℚ → ℚ → Prop
  | .horizontal y v, x, z => v.Has x ∧ y = z
  | .vertical x v, t, y => v.Has y ∧ x = t

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι}
    (L : List (Place X)) (tag : ι ↪ Fin (Fintype.card ι))

def hits (w : Wall) (p : Place X) :=
  ∃ (hp : p ∈ L) (x y : ℚ), w.on x y ∧ Shape tag hp x y

def wallSafe (iso : Finset (Bands.Segment (Place X))) (w : Wall) :=
  ∀ e ∈ iso, ∀ x y, w.on x y → ¬covers L tag x y e

def rate (C d τ : ℚ) := ⌈2+C/d+2*((4/τ^2)/τ)⌉₊

variable {P : Classes ι} {t s : Finset (Place P.X)} {tag} {L : List (Place P.X)}
    {iso : Finset (Bands.Segment (Place P.X))}

theorem Layout.side_bound (D : Layout P t L) (hd : 0 < P.d)
    (hs : s ⊆ t) (pay : ∀ i ∈ s, (bands P t).pay i ⊆ iso)
    (w : Wall) (hw : wallSafe L tag iso w) (touch : ∀ p ∈ s, hits L tag w p) :
    s.card ≤ rate P.X.capacity P.d P.τ := by
  cases w with
  | vertical x v =>
    have safe : Safe (P := P) L tag iso x v := fun e he y hy => hw e he x y ⟨hy,rfl⟩
    have meet (i) (hi : i ∈ s) :
        ∃ y, v.Has y ∧ Shape tag (D.member _ (hs hi)) x y := by
      obtain ⟨_,u,y,⟨hy,rfl⟩,h⟩ := touch i hi
      exact ⟨y,hy,h⟩
    exact_mod_cast (D.vertical hd safe s hs pay meet).trans (Nat.le_ceil _)
  | horizontal y v =>
    have meet (i) (hi : i ∈ s) :
        ∃ x, v.Has x ∧ Shape tag (D.member _ (hs hi)) x y := by
      obtain ⟨_,x,u,⟨hx,rfl⟩,h⟩ := touch i hi
      exact ⟨x,hx,h⟩
    have safe (i) (hi : i ∈ s) (x) (hx : v.Has x) :
        ¬OnBar tag (D.member _ (hs hi)) x y := fun h =>
      hw _ (pay _ hi (bar_mem _ _)) x y ⟨hx,rfl⟩ ⟨_,h⟩
    apply (horizontal (fun i hi j hj => D.legal i (hs hi) j (hs hj))
      (fun p hp => D.member p (hs hp)) (fun p hp => D.clock p (hs hp)) meet safe).trans
    have ht := D.pos
    have hc := P.X.cap_pos
    have e : (2:ℚ) ≤ 2+P.X.capacity/P.d+2*((4/P.τ^2)/P.τ) :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ P.X.capacity/P.d)).trans
        (le_add_of_nonneg_right (by positivity))
    exact_mod_cast e.trans (Nat.le_ceil _)

theorem Layout.walls (D : Layout P t L) (hd : 0 < P.d)
    (hs : s ⊆ t) (pay : ∀ i ∈ s, (bands P t).pay i ⊆ iso)
    (ws : List Wall) (hw : ∀ w ∈ ws, wallSafe L tag iso w)
    (touch : ∀ p ∈ s, ∃ w ∈ ws, hits L tag w p) :
    s.card ≤ ws.length * rate P.X.capacity P.d P.τ := by
  induction ws generalizing s with
  | nil =>
    have : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using touch p hp
    simp [this]
  | cons w ws ih =>
    let f := hits L tag w
    have H := D.side_bound hd (s := s.filter f) ((filter_subset _ _).trans hs)
      (fun p hp => pay p (mem_filter.mp hp).1) w (hw w List.mem_cons_self)
      (fun p hp => (mem_filter.mp hp).2)
    have T : (s.filter fun p => ¬f p).card ≤ ws.length * rate P.X.capacity P.d P.τ := by
      apply ih ((filter_subset _ _).trans hs) (fun p hp => pay p (mem_filter.mp hp).1)
        (fun v hv => hw v (List.mem_cons_of_mem _ hv))
      intro p hp
      obtain ⟨v,hv,ht⟩ := touch p (mem_filter.mp hp).1
      refine ⟨v,(List.mem_cons.mp hv).resolve_left ?_,ht⟩
      rintro rfl
      exact (mem_filter.mp hp).2 ht
    rw [List.length_cons,Nat.succ_mul,←card_filter_add_card_filter_not f,add_comm]
    exact Nat.add_le_add T H

end SAP.Contact.Drawing
