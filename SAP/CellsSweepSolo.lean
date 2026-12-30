/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepAudit

@[expose] public section

/-! A single ordinary slot always resets the higher-run bit. Its only credit is the profit paid at this slot. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


def singleStep (D : Job X m) (g : ℤ) (flag : Bool) (e : Frame ι) : Step ι m :=
  ⟨⟨e.src D.T,e.t,flag⟩,⟨e.dst D.T,e.t+1,false⟩,dates m e.t (e.t+1),
    fun _ => e.info D.T (level D.a (g+1)),none,e.pay X,⟨fun _ => e,Instance.skip,e.pay X⟩⟩

def ready (D : Job X m) (x y : ℚ) (g : ℤ) (e : Frame ι) : Prop :=
  e.Valid D.T D.R D.M ∧ e.tall.Nonempty ∧ y ≤ e.slack ∧ e.slack < level D.a (g+1) ∧
  ∀ f ∈ e.floor, x ≤ X.height f.tag.id

instance (D : Job X m) (x y : ℚ) (g : ℤ) (e : Frame ι) : Decidable (ready D x y g e) := by
  unfold ready; infer_instance

variable {e : Frame ι} {flag : Bool}

theorem solo (hn : e.tall.Nonempty) (hs : e.slack < level D.a (g+1))
    (he : e = L.projection D.T D.R w (cutoff D.a g) e.t) :
    Emits D g L (singleStep D g flag e) := by
  have hh : L.Ordinary D.T D.R (level D.a (g+1)) e.t :=
    (projected_ordinary (w := w) (x := cutoff D.a g)).mp
      ⟨by rw [←he]; exact hn,by rw [←he]; exact hs⟩
  refine ⟨fun _ => hh,?_⟩
  intro t ht
  have hi : e.t ≤ t.val ∧ t.val < e.t+1 := dates_mem.mp ht
  have he' : t.val = e.t := by omega
  rw [he']
  refine ⟨?_,fun _ _ _ _ => hh⟩
  change (e.info D.T (level D.a (g+1))).Good D.T L D.a g e.t
  exact he.symm ▸ projection_info (L := L) (T := D.T) (w := w) (R := D.R) (a := D.a)
    (g := g) (t := e.t)

def Proper (a : ℕ) (g : ℤ) (x y : ℚ) :=
  x = 0 ∧ y = 0 ∨ x = cutoff a g ∧ y = level a g

theorem single_ok (hr : ready D x y g e) (hp : Proper D.a g x y) :
    StepOK D x y g (singleStep D g flag e) := by
  obtain ⟨hv,hn,hl,hu,hs⟩ := hr
  have hh : Panel D.T D.R D.M (fun _ => e) e.t e.t (e.src D.T) (e.dst D.T) x y := by
    refine ⟨⟨fun _ h h' => le_antisymm h h',fun _ _ _ => hv,
      fun _ h h' => False.elim (h'.not_ge h)⟩,⟨le_rfl,hv.time⟩,rfl,rfl,fun _ _ _ => hl,
      fun _ _ _ => hs⟩
  refine ⟨Nat.lt_succ_self _,rfl,rfl,⟨.inr ⟨Nat.lt_succ_self _,hh⟩,?_⟩,?_⟩
  · intro L w hf
    have he : e = L.projection D.T D.R w x e.t := hf.agree _ le_rfl (Nat.lt_succ_self _)
    have h' : (L.projection D.T D.R w x e.t).pay X = X.value (L.paid w e.t) := by
      rcases hp with ⟨rfl,_⟩|⟨rfl,rfl⟩
      · rw [Frame.pay,projection_names hf.sample.witnesses (fun j _ _ => (X.pos j).le)]
      have hh' : level D.a g ≤ L.slack D.T D.R e.t :=
        hl.trans_eq (congrArg Frame.slack he)
      exact hf.sample.projection_pay hh' le_rfl
    refine ⟨Certified.empty,?_⟩
    change e.pay X = L.earnings X w e.t (e.t+1) + X.value Instance.skip.tasks
    rw [←he] at h'
    simp [earnings,Instance.skip,Instance.value] at h' ⊢
    exact h'
  intro hx L w hf
  subst x
  exact solo hn hu (hf.agree _ le_rfl (Nat.lt_succ_self _))

end Scene
end SAP.Quantitative.Saturation
