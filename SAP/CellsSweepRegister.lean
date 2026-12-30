/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepMinima

@[expose] public section

/-! The forward and backward registers of every selected crossing are forced by adjoining cuts and the two boundary tests. -/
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

namespace Wired
variable (h : Wired T R M q L w)
include h

variable (hp : L.Physical X R) (hr : 0 ≤ R)
include hp hr
open Signal


theorem step (ht : t < m) (hf : f ∈ (q t).floor) :
    Joins (L.Qualifier T R f.tag.id) t f.before f.after := by
  have hh := ((h.check ht).floor _ hf).update
  rw [h.date ht,h.reading_eq hp hr ht] at hh
  exact hh.congr meter_iff

theorem begins (ht : t < m) (hf : f ∈ (q t).floor) (he : f.tag.birth = t) :
    f.before.left = prev t ∧ (0 < t → L.Qualifier T R f.tag.id (t-1)) := by
  have hh := ((h.check ht).floor _ hf).started (he.trans (h.date ht).symm)
  rw [h.date ht,h.previous_eq hp hr ht] at hh
  refine ⟨hh.1,fun e => meter_iff.mp ?_⟩
  have ha := hh.2 e
  rw [prior,ite_eq_right e.ne'] at ha
  exact ha

theorem ends (ht : t < m) (hf : f ∈ (q t).floor) (he : f.tag.death = t+1) :
    f.after.right = nextAt m (t+1) ∧ (t+1 < m → L.Qualifier T R f.tag.id (t+1)) := by
  have hh := ((h.check ht).floor _ hf).stopped (by rw [h.date ht]; exact he)
  rw [h.date ht,h.following_eq hp hr ht] at hh
  exact ⟨hh.1,fun e => meter_iff.mp (hh.2 e)⟩

theorem left_ok (ht : t < m) (hf : f ∈ (q t).floor) :
    Before (L.Qualifier T R f.tag.id) t f.before.left := by
  induction t generalizing f with
  | zero =>
    have hh := ((h.check ht).floor _ hf).active.1
    rw [h.date ht] at hh
    obtain ⟨he,hp⟩ := h.begins hp hr ht hf (Nat.eq_zero_of_le_zero hh)
    rw [he]
    exact init_past hp
  | succ t ih =>
    have hh := ((h.check ht).floor _ hf).active.1
    rw [h.date ht] at hh
    rcases hh.eq_or_lt with he|hl
    · obtain ⟨he,hp⟩ := h.begins hp hr ht hf he
      rw [he]
      exact init_past hp
    obtain ⟨z,hz,he,hb⟩ := h.prev_floor (Nat.zero_le t) (by omega) hf (Nat.lt_succ_iff.mp hl)
    have h' : t < m := by omega
    rw [←hb,←he,(h.step hp hr h' hz).1]
    exact (ih h' hz).step

theorem right_ok (ht : t < m) (hf : f ∈ (q t).floor) :
    After (L.Qualifier T R f.tag.id) m (t+1) f.after.right := by
  have hu : t ≤ m := ht.le
  induction hu using Nat.decreasingInduction generalizing f with
  | self => exact False.elim (Nat.lt_irrefl _ ht)
  | of_succ t hu ih =>
    have hh := ((h.check ht).floor _ hf).active.2
    rw [h.date ht] at hh
    rcases Nat.eq_or_lt_of_le (show t+1 ≤ f.tag.death from hh) with he|hl
    · obtain ⟨he,hp⟩ := h.ends hp hr ht hf he.symm
      rw [he]
      exact init_future ht hp
    have hu' := hl.trans_le ((h.check ht).floor _ hf).dies.2
    obtain ⟨z,hz,he,hb⟩ := h.next_floor (Nat.zero_le t) (by omega) hf hl
    rw [←hb,←he,(h.step hp hr hu' hz).2]
    exact (ih hu' hz).step hu'

theorem registers (ht : t < m) (hf : f ∈ (q t).floor) :
    f.before = scan (L.Qualifier T R f.tag.id) m t ∧
    f.after = scan (L.Qualifier T R f.tag.id) m (t+1) := by
  have h₁ := h.left_ok hp hr ht hf
  have h₂ := h.right_ok hp hr ht hf
  obtain ⟨ha,hb⟩ := h.step hp hr ht hf
  exact ⟨Valid.unique ⟨h₁,by rw [hb]; exact h₂.step ht⟩ (Signal.correct _ _ _),
    Valid.unique ⟨by rw [ha]; exact h₁.step,h₂⟩ (Signal.correct _ _ _)⟩

theorem reply (ht : t < m) (hf : f ∈ (q t).floor) :
    f.reply = near (L.Qualifier T R f.tag.id) m t := by
  obtain ⟨ha,hb⟩ := h.registers hp hr ht hf
  rw [Crossing.reply,ha,hb]
  rfl

end Wired

end Scene
end SAP.Quantitative.Saturation
