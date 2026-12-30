/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedFit

@[expose] public section

/-!
# Lifetime access to the rounded comparison

The original edge gives a lower bound through the old address.
The maximizing edge gives a second bound independent of that address.
Both edge minima are attained, possibly at different slots.
-/
namespace SAP.Mixed.Plan
open Finset Tiny Cells
open Quantitative.Cutoff (e)
open Quantitative.Path.Sweep (Here)
open Menu (Item controls)
open Controls (path)

variable {ι : Type} [Fintype ι] {m : ℕ}
    {P : Classes ι} {T : Schedule P.X m} {rows : Answer ι} {y : ι → ℝ}
    {code : ι → Item P.X P.r m} {f : Fin m → Controls.Frame (Item P.X P.r m)}
    (h : Plan P T rows y code f) {i j : ι} {t : Fin m} {d : Bool}

include h

theorem floor_le (hi : i ∈ P.near) (d : Bool) (ha : Here T i t.val) :
    edgeMin P rows d i ≤ (controls T P.r h.layout.radius).levels (f t) d := by
  cases he : f t d with
  | none =>
    rw [Controls.levels,he]
    exact (at_room P rows d i).trans (Classes.room_bounds h.layout.fits hi).2
  | some v =>
    obtain ⟨j,hj,hj',rfl⟩ := (h.drawn t d v).mp he
    rw [h.level_at (t := t) hj hj']
    rcases hj with hm|⟨hm,hs⟩
    · rw [tall_measured hm]
      exact (at_room P rows d i).trans (P.minimum (mem_filter.mpr ⟨hm,ha.meet hj'⟩))
    · rw [h.layout.med hm]
      exact at_controller P rows hm (ha.meet hj') hs

theorem edge_attained (hi : i ∈ P.near) (d : Bool) :
    ∃ t : Fin m, Here T i t.val ∧
      (controls T P.r h.layout.radius).levels (f t) d = edgeMin P rows d i := by
  rcases attained P rows d i with he|⟨j,hj,hm,hd,he⟩
  · obtain ⟨j,hj,hv⟩ := P.witness hi
    obtain ⟨hj,hm⟩ := mem_filter.mp hj
    obtain ⟨t,ha,hb⟩ := Levels.simultaneous T hm
    exact ⟨t,ha,(h.level_at (t := t) (show owns P rows d j from Or.inl hj) hb).trans
      ((tall_measured hj).trans (hv.trans he.symm))⟩
  · obtain ⟨t,ha,hb⟩ := Levels.simultaneous T hm
    exact ⟨t,ha,(h.level_at (t := t) (show owns P rows d j from Or.inr ⟨hj,hd⟩) hb).trans
      ((h.layout.med hj).trans he.symm)⟩

theorem z_mem [LinearOrder ι] (hi : i ∈ P.near) : z P rows i ∈ Menu.slots P.X P.r := by
  obtain ⟨d,hd⟩ := maximizing P rows i
  rw [← hd]
  rcases attained P rows d i with he|⟨j,hj,_,_,he⟩
  · obtain ⟨j,hj,hv⟩ := P.witness hi
    rw [he,← hv,← tall_measured (rows := rows) (mem_filter.mp hj).1]
    exact h.layout.measured
  · rw [he,← h.layout.med hj]
    exact h.layout.measured

theorem scalar (hi : i ∈ P.near) (ha : Here T i t.val) :
    z P rows i ≤ (controls T P.r h.layout.radius).scalar (f t) :=
  max_le_max (h.floor_le (t := t) hi false ha) (h.floor_le (t := t) hi true ha)

theorem reserve [LinearOrder ι] (hi : i ∈ P.near) (hd : edgeMin P rows d i = z P rows i)
    (ha : Here T i t.val) : e*z P rows i/2 ≤ (controls T P.r h.layout.radius).free (f t) d := by
  have hh := h.floor_le (t := t) hi d ha
  rw [hd] at hh
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh trial.pos.le)
    (by norm_num : (0:ℚ) ≤ 2)).trans (Controls.allowance T _ (h.valid t) d)

variable {D : ι → Bool} (hd : Position.Sides P y D)
include hd

theorem old_room (hi : i ∈ P.near) (hj : owns P rows (D i) j) (hm : P.X.Meet i j) :
    inward P.X y (D i) i + P.X.height i ≤ old P y (D i) j := by
  have hu : inward P.X y (D i) i + P.X.height i ≤ (P.r:ℝ) :=
    (hd.range _ hi).trans (Rat.cast_le.mpr (Classes.room_bounds h.layout.fits hi).2)
  apply le_min hu
  rcases hj with hj|⟨hj,_⟩
  · exact hd.access i hi j (mem_filter.mpr ⟨hj,hm⟩)
  · have hmj := h.layout.medium hj
    have hl : (P.r:ℝ) < P.X.height j :=
      Rat.cast_lt.mpr (h.layout.narrow.trans_le (mem_filter.mp hmj).2)
    have hj' := (Classes.mem_rest (mem_filter.mp hmj).1).1
    have hf := inward_fits h.layout.fits (D i)
    have hs := Position.sub_near P hi
    have hn : i ≠ j := by rintro rfl; linarith only [hl,hu,hf.bottom i hs]
    rcases hf.sep i hs j hj' hn hm with he|he
    · exact he
    · linarith only [hu,hl,he,hf.bottom j hj',P.X.height_pos i]

theorem inward_bound (hi : i ∈ P.near) :
    inward P.X y (D i) i + P.X.height i ≤ z P rows i := by
  apply le_trans _ (Rat.cast_le.mpr (below_z P rows (D i) i))
  rcases attained P rows (D i) i with he|⟨j,hj,hm,hs,he⟩
  · rw [he]; exact hd.range _ hi
  · have ho : owns P rows (D i) j := Or.inr ⟨hj,hs⟩
    rw [he,← h.layout.med hj]
    exact (h.old_room hd hi ho hm).trans (h.layout.old_bounds ho).2

theorem ordinary (hi : i ∈ P.near) (ha : Here T i t.val) :
    (1-2*(e:ℝ))*inward P.X y (D i) i ≤ (controls T P.r h.layout.radius).free (f t) (D i) := by
  have hp : (0:ℝ) ≤ 1-2*e := by norm_num [e,Quantitative.Cutoff.n]
  have hb : inward P.X y (D i) i ≤ inward P.X y (D i) i + P.X.height i :=
    le_add_of_nonneg_right (P.X.height_pos i).le
  cases he : f t (D i) with
  | none =>
    rw [Controls.free,he]
    have hu := (hb.trans (hd.range i hi)).trans (Rat.cast_le.mpr (Classes.room_bounds h.layout.fits hi).2)
    exact (mul_le_of_le_one_left ((inward_fits h.layout.fits (D i)).bottom i (Position.sub_near P hi))
      (by have he : (0:ℝ) ≤ e := Rat.cast_nonneg.mpr trial.pos.le; linarith)).trans hu
  | some v =>
    obtain ⟨j,hj,hj',rfl⟩ := (h.drawn t (D i) v).mp he
    rw [h.width_at (t := t) hj hj']
    exact (mul_le_mul_of_nonneg_left (hb.trans (h.old_room hd hi hj (ha.meet hj'))) hp).trans
      ((h.info _ _ hj).old _ hj)

end SAP.Mixed.Plan
