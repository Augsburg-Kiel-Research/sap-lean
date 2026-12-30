/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.JointListed

@[expose] public section

namespace SAP.Joint
open Finset
variable {ι : Type}

open Quantitative Quantitative.Price Quantitative.Saturation
open Position (Sides sub_near)
open Tiny (inward inward_fits)
open scoped Classical
variable [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {i j A k : ι} {B : ℚ}

variable {R : Pins P y D a B} {U l u : Finset ι} {d : Bool} {w : ι → Bool}
    (h : Visible R U d w)

open Contact (large Place Listing flip reflect candidates)
open Contact.Drawing (bot top height center)
open Dissection
variable {L : List (Place P.X)} {t : Finset (Place P.X)} {p q : Place P.X}

theorem Listed.lift {S G : List ℚ} {ids : List ι} {ans : Answer ι}
    (F : Listed R U d w l u ans) (ha : Listing P.X (large P) l u P.r S G ans)
    (all : ∀ i, i ∈ ids) :
    ∃ t, Drawing R U d w t (candidates P.X ids S G) ∧
      t.sum (Contact.data P.X).weight = P.X.value ans.tasks := by
  obtain ⟨t,leg,hv,he,v⟩ :=
    Contact.lift_at (P := P) (Watch R) (fun i hi => watch R i (fun hs =>
      F.vis.sub (extra (F.lo ((F.task ha hi).2 hs)) hs))) ha all
  have name (p) (hp : p ∈ t) : p.val.1 ∈ ans.tasks := by
    rw [← he]
    exact mem_image_of_mem (Contact.data P.X).name hp
  have task (p) (hp : p ∈ t) := F.task ha (name p hp)
  have addr (p) (hp : p ∈ t) : bot p = ans.addr p.val.1 := (hv p hp).2.2
  refine ⟨t,⟨F.geom,F.vis,leg,fun _ hp => Contact.Drawing.starts hp,fun p hp => (hv p hp).1,
    fun p hp => (hv p hp).2.1,?_,?_,?_,?_,?_⟩,v⟩
  · intro p hp
    exact (task p hp).1.imp (fun e => F.lo e) (Or.imp_left fun e => F.up e)
  · intro p hp hl
    have e := (task p hp).1.resolve_right (fun k => k.elim
      (fun hu => disjoint_left.mp (split F.vis) hl (F.up hu))
      (small_excludes (low_spec F.vis hl).1))
    rw [addr p hp]
    exact F.low _ e
  · intro p hp hu
    have e := ((task p hp).1.resolve_left (fun hl =>
      disjoint_left.mp (split F.vis) (F.lo hl) hu)).resolve_right (small_excludes (upper_spec hu).1)
    have h' := F.high _ e
    unfold Contact.flip at h'
    rw [Rat.cast_sub,Rat.cast_sub] at h'
    rw [top,addr p hp,Rat.cast_add,← sub_sub]
    exact h'
  · intro p hp hs
    rw [addr p hp]
    exact F.hold _ ((task p hp).2 hs) hs
  · intro p hp q hq h₁ h₂ hm he
    rw [top,addr p hp,addr q hq]
    exact F.order _ ((task p hp).2 h₁) _ ((task q hq).2 h₂) hm he

end SAP.Joint
