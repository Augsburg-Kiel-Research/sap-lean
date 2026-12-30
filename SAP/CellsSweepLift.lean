/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepGapStep

@[expose] public section

/-! A stored higher answer supplies one tile. After restoring the omitted actors we check the trace and check that pruning recovers the child. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [DecidableEq ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}

variable {P B : Fence ι}


def liftRow (X : Instance ι) (c : ℚ) (P B : Fence ι) (F : Parcel ι) : Parcel ι :=
  { F with frame := fun t => (F.frame t).restore (carry X c P B) }

def liftStep (D : Job X m) (g : ℤ) (l v : ℕ) (P B : Fence ι) (F : Parcel ι) : Step ι m :=
  let c := cutoff D.a (g+1)
  let W := decode D.T l (v-1) D.a (g+1) (P.visible X c) (B.visible X c)
  ⟨⟨P,l,false⟩,⟨B,v,true⟩,dates m l v,
    fun t => read D.T P B (level D.a (g+1)) t.val,
    some ⟨l,v-1,W⟩,F.credit,liftRow X c P B F⟩

def passes (D : Job X m) (x : ℚ) (g : ℤ) (l v : ℕ) (P B : Fence ι) (F : Parcel ι) :=
  let c := cutoff D.a (g+1)
  let q := (liftRow X c P B F).frame
  l < v ∧ Panel D.T D.R D.M q l (v-1) P B x (level D.a (g+1)) ∧
  ∀ t ∈ Ico l v, (q t).visible X c = F.frame t

instance (D : Job X m) (x : ℚ) (g : ℤ) (l v : ℕ) (P B : Fence ι) (F : Parcel ι) :
    Decidable (passes D x g l v P B F) := by unfold passes; dsimp only; infer_instance

omit [DecidableEq ι] in
theorem Proper.lower (h : Proper a g x y) :
    x ≤ cutoff a (g+1) ∧ y ≤ level a (g+1) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(cutoff_pos _ _).le,(positive _).le⟩
  have hh := level_mono a (show g ≤ g+1 by omega)
  exact ⟨div_le_div_of_nonneg_right hh (by norm_num),hh⟩

theorem lift_reports (hh : L.High D.T D.R l (v-1) (level D.a (g+1)))
    (hw : L.Witnesses D.T D.R w) (hl : l < v) (hu : v ≤ m) :
    Emits D g L (liftStep D g l v (L.gate D.T D.R w (cutoff D.a g) l)
      (L.gate D.T D.R w (cutoff D.a g) v) F) := by
  have he : v-1+1 = v := by omega
  have h₀ : cutoff D.a g ≤ cutoff D.a (g+1) :=
    (Proper.lower (a := D.a) (g := g) (y := level D.a g) (.inr ⟨rfl,rfl⟩)).1
  refine ⟨fun h => False.elim (Bool.false_ne_true h),?_⟩
  intro t ht
  have hi : l ≤ t.val ∧ t.val < v := dates_mem.mp ht
  refine ⟨?_,?_⟩
  · have hs := replay_good hh hw hi.1 (Nat.le_sub_one_of_lt hi.2)
    rw [replay,he] at hs
    exact hs
  intro u _ _ h
  refine ⟨hi.1,Nat.le_sub_one_of_lt hi.2,.inl ⟨hh,?_⟩,?_⟩
  · have hs := correct hh hw (Nat.le_sub_one_of_lt hl) (by omega)
    rw [record,he,←gate_visible (t := l) h₀,←gate_visible (t := v) h₀] at hs
    exact hs
  intro hs
  change v-1 < u at hs
  change L.Ordinary D.T D.R (level D.a (g+1)) (v-1+1)
  rw [he]
  exact h rfl (show v ≤ u by omega)

theorem lift_ok (hp : Proper D.a g x y) (ha : passes D x g l v P B F)
    {p b : Vertex ι} (hs : startTime p = l) (he : startTime b = v)
    (hF : GoodRow D (cutoff D.a (g+1)) (level D.a (g+1)) (g+1) p b F) :
    StepOK D x y g (liftStep D g l v P B F) := by
  obtain ⟨hl,hh,hq⟩ := ha
  have hc : GoodRow D x (level D.a (g+1)) (g+1) (P,l,false) (B,v,true)
      (liftRow X (cutoff D.a (g+1)) P B F) := by
    refine ⟨.inr ⟨hl,hh⟩,?_⟩
    intro L w hf
    have hg := hF.sound L w
    rw [hs,he] at hg
    apply hg
    refine ⟨hf.sample,hf.side,?_⟩
    intro t ht hu
    rw [← hq _ (mem_Ico.mpr ⟨ht,hu⟩),hf.agree _ ht hu,projection_visible hp.lower.1]
  refine ⟨hl,rfl,rfl,⟨.inr ⟨hl,⟨hh.toStrip,hh.range,hh.start,hh.stop,
    fun _ h h' => hp.lower.2.trans (hh.high _ h h'),hh.large⟩⟩,hc.sound⟩,?_⟩
  intro hx L w hf
  subst x
  have h₀ : v-1 < m := hh.range.2
  obtain ⟨hs',he',hh'⟩ := hc.gates hl hf
  change P = L.gate D.T D.R w (cutoff D.a g) l at hs'
  change B = L.gate D.T D.R w (cutoff D.a g) v at he'
  rw [hs',he']
  exact lift_reports hh' hf.sample.witnesses hl (by omega)

end Scene
end SAP.Quantitative.Saturation
