/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepQuiet

@[expose] public section

/-! In a terminal gap the central instance is solved on exactly the tasks contained in the gap. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {P B : Fence ι}


def emptyFrame (D : Job X m) (l v : ℕ) (P B : Fence ι) := blank X D.R l v P B
def gapStep (D : Job X m) (g : ℤ) (l v : ℕ) (P B : Fence ι) : Step ι m :=
  let q := emptyFrame D l v P B
  let z := D.seed l v
  ⟨⟨P,l,false⟩,⟨B,v,true⟩,dates m l v,fun t => (q t.val).info D.T (level D.a (g+1)),
    some ⟨l,v-1,⟨∅,∅⟩⟩,X.value z.tasks,⟨q,z,X.value z.tasks⟩⟩

def gapPass (D : Job X m) (x y : ℚ) (l v : ℕ) (P B : Fence ι) :=
  l < v ∧ Panel D.T D.R D.M (emptyFrame D l v P B) l (v-1) P B x y

instance (D : Job X m) (x y : ℚ) (l v : ℕ) (P B : Fence ι) :
    Decidable (gapPass D x y l v P B) := by unfold gapPass; infer_instance

theorem gap_quiet (h : gapPass D x y l v P B)
    (hf : FitsRow D x l v (gapStep D g l v P B).saved L w) : L.Quiet D.T l v := by
  obtain ⟨hl,hh⟩ := h
  have hm := hh.range.2
  refine ⟨⟨hl,by omega⟩,?_⟩
  intro t ht hu A ha
  have hd : L.tallTag A (w A) ∈ (L.projection D.T D.R w x t).tall :=
    projection_tall.mpr ⟨A,ha,rfl⟩
  rw [←hf.agree _ ht hu] at hd
  exact notMem_empty _ hd

theorem gap_step_ok (h : gapPass D x y l v P B) : StepOK D x y g (gapStep D g l v P B) := by
  refine ⟨h.1,rfl,rfl,⟨.inr ⟨h.1,h.2⟩,?_⟩,?_⟩
  · intro L w hf
    have hh := gap_quiet h hf
    have ha := D.seed_ok l v
    refine ⟨⟨ha.1,fun i hi => ⟨(ha.2 _ hi).1,(ha.2 _ hi).2.1⟩,?_⟩,?_⟩
    · intro i hi
      obtain ⟨hl,hu,he⟩ := ha.2 _ hi
      refine .inl ⟨?_,he⟩
      rintro ⟨A,hA,hm⟩
      obtain ⟨t,hi',ha'⟩ := overlap D.T hm
      exact hh.absent _ (hl.trans hi'.1) (hi'.2.trans_lt hu) A ⟨hA,ha'⟩
    change X.value (D.seed l v).tasks = L.earnings X w l v + X.value (D.seed l v).tasks
    rw [hh.none_paid hf.sample,zero_add]
  intro hx L w hf
  subst x
  have hh := gap_quiet h hf
  refine ⟨fun h => False.elim (Bool.false_ne_true h),?_⟩
  intro t ht
  have hi : l ≤ t.val ∧ t.val < v := dates_mem.mp ht
  refine ⟨?_,?_⟩
  · change ((gapStep D g l v P B).saved.frame t.val).info D.T (level D.a (g+1)) |>.Good D.T L D.a g t.val
    rw [hf.agree _ hi.1 hi.2]
    exact projection_info
  intro u _ _ h'
  refine ⟨hi.1,Nat.le_sub_one_of_lt hi.2,.inr ⟨?_,rfl⟩,?_⟩
  · intro t ht hu
    change t ≤ v-1 at hu
    exact hh.absent t ht (by omega)
  intro he
  change v-1 < u at he
  change L.Ordinary D.T D.R (level D.a (g+1)) (v-1+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v)]
  exact h' rfl (show v ≤ u by omega)

end Scene
end SAP.Quantitative.Saturation
