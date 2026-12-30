/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepExterior

@[expose] public section

/-! A query at an input arrival consults only a bounded record. The same test applies to a whole call and to a wholly contained higher run. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

structure Survey (ι : Type) where
  tall : Finset ι
  floor : Finset (ι × Reply × Reply)
deriving DecidableEq

def Survey.ask (T : Schedule X m) (W : Survey ι) (l u : ℕ) (i : ι) :=
  ∃ A ∈ W.tall, X.Meet i A ∧ ∃ q ∈ W.floor, X.Meet i q.1 ∧
    let e := anchor T l u A q.1
    let ans := if T.first A ≤ l then q.2.1 else q.2.2
    ans.yes (min (T.first i) e) (max (T.last i) e)

instance (T : Schedule X m) (W : Survey ι) (l u : ℕ) (i : ι) :
    Decidable (W.ask T l u i) := by unfold Survey.ask; infer_instance

variable {l u a : ℕ} {g : ℤ}

structure Survey.Sound (T : Schedule X m) (L : Scene ι) (R : ℚ)
    (l u a : ℕ) (g : ℤ) (W : Survey ι) : Prop where
  mark : ∀ A ∈ W.tall, A ∈ L.H ∧ L.v A < level a g
  task : ∀ q ∈ W.floor, q.1 ∈ L.F ∧ L.u q.1 < level a g
  marks : ∀ A ∈ L.H, enters T l u A → L.v A < level a g → A ∈ W.tall
  tasks : ∀ j ∈ L.F, enters T l u j → cutoff a g ≤ X.height j → L.u j < level a g →
    ∃ q ∈ W.floor, q.1 = j
  left : ∀ q ∈ W.floor, q.2.1.valid l u (max l (T.first q.1)) (L.Qualifier T R q.1)
  right : ∀ q ∈ W.floor, q.2.2.valid l u (min u (T.last q.1)) (L.Qualifier T R q.1)

theorem Survey.Sound.reply {W : Survey ι} (h : W.Sound T L R l u a g)
    (hp : L.Physical X R) (hs : L.Separate X) (hr : 0 ≤ R)
    (high : L.High T R l u (level a g)) (hi : inside T l u i)
    (ha : A ∈ W.tall) (hia : X.Meet i A) {q : ι × Reply × Reply}
    (hq : q ∈ W.floor) (hij : X.Meet i q.1) :
    L.Qualifies X i q.1 ↔
      (if T.first A ≤ l then q.2.1 else q.2.2).yes
        (min (T.first i) (anchor T l u A q.1)) (max (T.last i) (anchor T l u A q.1)) := by
  obtain ⟨hA,hv⟩ := h.mark _ ha
  have he := high.tall hp hi hA hia hv
  apply hp.reply hs hr hA (h.task _ hq).1 hi he hia hij
  unfold anchor
  split
  · exact h.left _ hq
  exact h.right _ hq

theorem Survey.Sound.test {W : Survey ι} (h : W.Sound T L R l u a g)
    (hp : L.Physical X R) (hs : L.query → L.Separate X) (hr : 0 ≤ R)
    (high : L.High T R l u (level a g)) (hi : inside T l u i) :
    L.Test X i (level a g) ↔ L.query ∧ W.ask T l u i := by
  rw [Test,or_iff_right (high.no_find hp hi)]
  apply and_congr_right
  intro ht
  constructor
  · rintro ⟨⟨A,hA,hia,hv⟩,j,hj,hij,hu,hq⟩
    have ha := h.marks A hA (high.tall hp hi hA hia hv) hv
    obtain ⟨q,hq',rfl⟩ := h.tasks j hj (high.floor hp hi hj hij hu) (high.focus hp hi hq) hu
    exact ⟨A,ha,hia,q,hq',hij,(h.reply hp (hs ht) hr high hi ha hia hq' hij).mp hq⟩
  rintro ⟨A,ha,hia,q,hq,hij,he⟩
  obtain ⟨hA,hv⟩ := h.mark A ha
  obtain ⟨hj,hu⟩ := h.task _ hq
  exact ⟨⟨A,hA,hia,hv⟩,q.1,hj,hij,hu,(h.reply hp (hs ht) hr high hi ha hia hq hij).mpr he⟩

end Scene
end SAP.Quantitative.Saturation
