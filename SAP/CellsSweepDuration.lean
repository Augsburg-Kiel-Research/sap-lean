/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepRegister

@[expose] public section

/-! No crossing may start too late or end too soon. The first and last register values coincide with the two canonical replies. -/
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


theorem reaches_none (ht : t < m) (hf : f ∈ (q t).floor)
    (hb : f.tag.birth ≤ s) (hd : s < f.tag.death) (hh : ¬Here T f.tag.id s) :
    ¬L.Qualifier T R f.tag.id s := by
  have hs := hd.trans_le ((h.check ht).floor _ hf).dies.2
  obtain ⟨z,hz,he⟩ := h.floor (Nat.zero_le _) (Nat.le_sub_one_of_lt ht) hf
    (Nat.zero_le _) (Nat.le_sub_one_of_lt hs) hb hd
  have ha := ((h.check hs).floor _ hz).outside
  rw [h.date hs,h.reading_eq hp hr hs,he,meter_iff] at ha
  exact ha hh

theorem birth (ht : t < m) (hf : f ∈ (q t).floor) :
    f.tag.birth = L.firstSlot T R f.tag.id := by
  have h' := (h.check ht).floor _ hf
  have hl := h'.born
  have hu := (T.length f.tag.id).trans_lt h'.dies.1
  have hd := h'.dies.2
  have hs := start_spec (Signal.correct (L.Qualifier T R f.tag.id) m (T.first f.tag.id))
  unfold firstSlot
  rcases lt_trichotomy f.tag.birth (start (scan (L.Qualifier T R f.tag.id) m (T.first f.tag.id))) with hlt|e|hgt
  · have hh := hs.1
    exact False.elim (h.reaches_none hp hr ht hf (s := start (scan (L.Qualifier T R f.tag.id)
      m (T.first f.tag.id)) - 1) (by omega) (by omega) (fun ha => by have := ha.1; omega)
      (hs.2.1 (by omega)))
  · exact e
  have hs' : f.tag.birth < m := by omega
  obtain ⟨z,hz,he⟩ := h.floor (Nat.zero_le _) (Nat.le_sub_one_of_lt ht) hf
    (Nat.zero_le _) (Nat.le_sub_one_of_lt hs') le_rfl (by omega)
  have he' := (h.begins hp hr hs' hz (by rw [he])).2 (by omega)
  rw [he] at he'
  exact False.elim (hs.2.2 _ (by omega) (by omega) he')

theorem death (ht : t < m) (hf : f ∈ (q t).floor) :
    f.tag.death = L.afterSlot T R f.tag.id := by
  have h' := (h.check ht).floor _ hf
  have hl := h'.born.trans (T.length _)
  obtain ⟨hu,hd⟩ := h'.dies
  have hs := stop_spec (show T.last f.tag.id + 1 ≤ m from T.ends _)
    (Signal.correct (L.Qualifier T R f.tag.id) _ _)
  unfold afterSlot
  rcases lt_trichotomy f.tag.death (stop m (scan (L.Qualifier T R f.tag.id) m (T.last f.tag.id+1))) with hlt|e|hgt
  · have hh := hs.2.1
    have hs' : f.tag.death - 1 < m := by omega
    obtain ⟨z,hz,he⟩ := h.floor (Nat.zero_le _) (Nat.le_sub_one_of_lt ht) hf
      (Nat.zero_le _) (Nat.le_sub_one_of_lt hs') (by omega) (by omega)
    have he' := (h.ends hp hr hs' hz (by rw [he]; omega)).2 (by omega)
    rw [he,show f.tag.death-1+1 = f.tag.death by omega] at he'
    exact False.elim (hs.2.2.2 _ hu hlt he')
  · exact e
  have hh := hs.1
  exact False.elim (h.reaches_none hp hr ht hf (s := stop m (scan (L.Qualifier T R f.tag.id)
    m (T.last f.tag.id+1))) (by omega) hgt (fun ha => by have := ha.2; omega)
    (hs.2.2.1 (by omega)))

theorem head_eq (ht : t < m) (hf : f ∈ (q t).floor) :
    f.tag.head = near (L.Qualifier T R f.tag.id) m (T.first f.tag.id) := by
  obtain ⟨z,hz,he⟩ := h.pick_floor ht hf (s := T.first f.tag.id) ⟨le_rfl,T.length _⟩
  have hs := (T.length f.tag.id).trans_lt (T.ends _)
  have hh := ((h.check hs).floor _ hz).head (by rw [he,h.date hs])
  rw [h.reply hp hr hs hz,he] at hh
  exact hh.symm

theorem tail_eq (ht : t < m) (hf : f ∈ (q t).floor) :
    f.tag.tail = near (L.Qualifier T R f.tag.id) m (T.last f.tag.id) := by
  obtain ⟨z,hz,he⟩ := h.pick_floor ht hf (s := T.last f.tag.id) ⟨T.length _,le_rfl⟩
  have hs := T.ends f.tag.id
  have hh := ((h.check hs).floor _ hz).tail (by rw [he,h.date hs])
  rw [h.reply hp hr hs hz,he] at hh
  exact hh.symm

end Wired

end Scene
end SAP.Quantitative.Saturation
