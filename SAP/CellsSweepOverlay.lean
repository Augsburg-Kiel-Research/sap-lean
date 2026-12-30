/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepMute

@[expose] public section

/-! A replacement may alter the interior marks and labels. Below the threshold the boundary labels and adjacent meter readings agree. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}
variable {M : Menu ι} {d : TallTag ι} {e : Frame ι} {f z : Crossing ι}
variable [DecidableEq ι] {w : ι → ℕ} {a l u : ℕ} {g : ℤ} {x : ℚ}

variable {q : ℕ → Frame ι} {s : ℕ} {v : FloorTag ι}

variable {p : Frame ι} {J : Finset (Crossing ι)}


def Frame.restore (e : Frame ι) (J : Finset (Crossing ι)) := { e with floor := e.floor ∪ J }

structure Overlay (T : Schedule X m) (R : ℚ) (M : Menu ι) (a : ℕ) (g : ℤ)
    (p e : Frame ι) (J : Finset (Crossing ι)) : Prop where
  old : p.Valid T R M
  fresh : e.Valid T R M
  date : e.t = p.t
  high : level a g ≤ e.slack
  narrow : M.κ ≤ 1/10
  radius : 2*R < X.capacity
  small : ∀ f ∈ J, f ∈ p.floor ∧ X.height f.tag.id < cutoff a g
  large : ∀ z ∈ e.floor, cutoff a g ≤ X.height z.tag.id
  silent : ∀ f ∈ J, f.before = f.after ∧ f.tag.witness ≠ e.t
  start : ∀ f ∈ J, f.tag.birth = e.t → e.previous = p.previous
  stop : ∀ f ∈ J, f.tag.death = e.t+1 → e.following = p.following
  marks : ∀ d ∈ e.tall, d.label.v < level a g → d ∈ p.tall
  bodies : ∀ z ∈ e.floor, z.tag.label.u < level a g → ∃ f ∈ p.floor, f.tag = z.tag

set_option exponentiation.threshold 2048

namespace Overlay

variable (h : Overlay T R M a g p e J)
include h

omit [DecidableEq ι] in
theorem no_pair (hd : d ∈ e.tall) (hf : f ∈ J) : ¬close X M d.id f.tag.id := by
  intro hc
  have hh : 0 < level a g := positive _
  have hu := h.high.trans (h.fresh.tall _ hd).value.2.2
  have hk := mul_le_mul_of_nonneg_right h.narrow (hh.le.trans hu)
  have hs := (h.small _ hf).2
  unfold cutoff at hs
  unfold close at hc
  linarith only [hc,hk,hu,hs,hh]

omit [DecidableEq ι] in
theorem silent_at (hf : f ∈ J) : ¬reaches X f.tag.id e.reading := by
  rcases eq_empty_or_nonempty e.tall with he|⟨d,hd⟩
  · rw [(h.fresh.gap he).2]
    exact id
  intro hc
  have hd' := h.fresh.tall _ hd
  rw [hd'.reading] at hc
  have hh : 0 < level a g := positive _
  have hs := (h.small _ hf).2
  have hw : level a g / 2^96 ≤ min d.label.band e.slack :=
    le_min ((div_le_div_of_nonneg_right (h.high.trans hd'.value.2.2) (by norm_num)).trans hd'.wide.1)
      (by linarith only [hh,h.high])
  unfold cutoff at hs
  change (1-1/2^146)*min d.label.band e.slack ≤ X.height f.tag.id at hc
  linarith only [hc,hw,hh,hs]

omit [DecidableEq ι] in
theorem fits (hd : d ∈ e.tall) (hf : f ∈ J) : e.Fits T M d f := by
  have hz := h.fresh.tall _ hd
  obtain ⟨hf',hs⟩ := h.small _ hf
  have hv := h.old.floor _ hf'
  refine ⟨?_,?_,fun _ hc => False.elim (h.no_pair hd hf hc)⟩
  · intro he
    have hu := hz.place.2.2
    unfold r at hu
    rw [←he] at hu
    linarith only [hu,h.radius,hv.place.1,hv.place.2.1]
  intro hh
  rcases lt_or_ge d.label.v (level a g) with hlt|hge
  · rw [h.date] at hh
    exact (h.old.fits _ (h.marks _ hd hlt) _ hf').split hh
  have he := (hv.place.2.2.trans hv.walls.2.2).trans
    ((mul_le_mul_of_nonneg_left hs.le (by norm_num : (0:ℚ) ≤ 2)).trans (cutoff_below _ _))
  exact he.trans ((div_le_div_of_nonneg_right hge (by norm_num)).trans hz.clear.1)

omit [DecidableEq ι] in
theorem stacked (hz : z ∈ e.floor) (hf : f ∈ J) : e.Stacked T M f z ∧ e.Stacked T M z f := by
  obtain ⟨hf',hs⟩ := h.small _ hf
  have hh := hs.trans_le (h.large _ hz)
  have hn : f.tag.id ≠ z.tag.id := fun he => hh.ne (congrArg X.height he)
  refine ⟨⟨fun he => False.elim (hn he),?_⟩,⟨fun he => False.elim (hn he.symm),?_⟩⟩
  · intro _ h₁ h₂
    rcases lt_or_ge z.tag.label.u (level a g) with hlt|hge
    · obtain ⟨z',hz',e'⟩ := h.bodies _ hz hlt
      rw [h.date] at h₁ h₂
      rw [←e'] at h₂ hn ⊢
      exact (h.old.stacked _ hf' _ hz').2 hn h₁ h₂
    have hv := h.old.floor _ hf'
    have he := (hv.place.2.2.trans hv.walls.2.2).trans
      ((mul_le_mul_of_nonneg_left hs.le (by norm_num : (0:ℚ) ≤ 2)).trans (cutoff_below _ _))
    refine ⟨.inl (he.trans ((div_le_div_of_nonneg_right hge
      (by norm_num)).trans (h.fresh.floor _ hz).walls.1)),?_⟩
    intro _ _
    unfold cutoff at hs
    linarith only [hge,hs,show 0 < level a g from positive _]
  intro _ h₁ h₂
  refine ⟨?_,fun _ hle => False.elim (hh.not_ge hle)⟩
  rcases lt_or_ge z.tag.label.u (level a g) with hlt|hge
  · obtain ⟨z',hz',e'⟩ := h.bodies _ hz hlt
    rw [h.date] at h₁ h₂
    rw [←e'] at h₁ hn ⊢
    exact ((h.old.stacked _ hz' _ hf').2 hn.symm h₁ h₂).1
  have hv := h.old.floor _ hf'
  have he := (hv.place.2.2.trans hv.walls.2.2).trans
    ((mul_le_mul_of_nonneg_left hs.le (by norm_num : (0:ℚ) ≤ 2)).trans (cutoff_below _ _))
  exact .inr (he.trans ((div_le_div_of_nonneg_right hge
    (by norm_num)).trans (h.fresh.floor _ hz).walls.1))

end Overlay

end Scene
end SAP.Quantitative.Saturation
