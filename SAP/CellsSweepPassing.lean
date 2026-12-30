/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepLift

@[expose] public section

/-! Both admissible replacement types pass their finite row checks in the comparison. Gaps have a unique blank trace. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {P B : Fence ι}


theorem Panel.change {T : Schedule X m} {M : Menu ι} {R : ℚ} {q q' : ℕ → Frame ι}
    (h : Panel T R M q l u P B x y) (he : ∀ t, l ≤ t → t ≤ u → q' t = q t) :
    Panel T R M q' l u P B x y := by
  refine ⟨⟨?_,?_,?_⟩,h.range,?_,?_,?_,?_⟩
  · intro t hl hu; rw [he _ hl hu,h.dated _ hl hu]
  · intro t hl hu; rw [he _ hl hu]; exact h.checked _ hl hu
  · intro t hl hu; rw [he _ hl hu.le,he _ (by omega) hu,h.link _ hl hu]
  · rw [he _ le_rfl h.range.1,h.start]
  · rw [he _ h.range.1 le_rfl,h.stop]
  · intro t hl hu; rw [he _ hl hu]; exact h.high _ hl hu
  intro t hl hu; rw [he _ hl hu]; exact h.large _ hl hu

theorem Sample.properPanel (h : Sample D.T D.R D.M L w) (hp : Proper D.a g x y)
    (hl : l < v) (hu : v ≤ m) (hh : L.High D.T D.R l (v-1) y) :
    Panel D.T D.R D.M (L.projection D.T D.R w x) l (v-1) (L.gate D.T D.R w x l)
      (L.gate D.T D.R w x v) x y := by
  have he : v-1+1 = v := by omega
  have hm : v-1 < m := by omega
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨⟨fun _ _ _ => rfl,?_,fun _ _ _ => projection_stop.trans projection_start.symm⟩,
      ⟨by omega,hm⟩,projection_start,?_,hh,fun _ _ _ f _ => (X.pos _).le⟩
    · intro t _ ht
      exact projection_valid h.physical h.hr h.listed (fun _ _ _ => (X.pos _).le)
        h.separate (ht.trans_lt hm) h.witnesses
    rw [projection_stop,he]
  have ha := h.panel (by omega : l ≤ v-1) hm hh le_rfl
  rwa [he] at ha

theorem Sample.gap_pass (h : Sample D.T D.R D.M L w) (hp : Proper D.a g x y)
    (hh : L.High D.T D.R l (v-1) y) (hq : L.Quiet D.T l v) :
    gapPass D x y l v (L.gate D.T D.R w x l) (L.gate D.T D.R w x v) := by
  obtain ⟨hl,hu⟩ := hq.range
  exact ⟨hl,(h.properPanel hp hl hu hh).change fun _ ht ht' => hq.blank_eq h ht (by omega)⟩

theorem Sample.lift_pass (h : Sample D.T D.R D.M L w) (hp : Proper D.a g x y)
    (hl : l < v) (hh : L.High D.T D.R l (v-1) (level D.a (g+1)))
    (hs : startTime p = l) (he : startTime b = v)
    (h₁ : p.1 = L.gate D.T D.R w (cutoff D.a (g+1)) l)
    (h₂ : b.1 = L.gate D.T D.R w (cutoff D.a (g+1)) v)
    (hF : GoodRow D (cutoff D.a (g+1)) (level D.a (g+1)) (g+1) p b F) :
    passes D x g l v (L.gate D.T D.R w x l) (L.gate D.T D.R w x v) F := by
  have ha := hF.cart.panel (by omega)
  rw [hs,he,h₁,h₂] at ha
  have hv : v-1+1 = v := by omega
  have hi := h.inflate hh hp.lower.1 (q := F.frame)
  unfold sideLoad at hi
  rw [hv] at hi
  obtain ⟨hh,hj⟩ := hi ha
  exact ⟨hl,hh,fun _ ht => hj _ (mem_Ico.mp ht).1 (Nat.le_sub_one_of_lt (mem_Ico.mp ht).2)⟩

end Scene
end SAP.Quantitative.Saturation
