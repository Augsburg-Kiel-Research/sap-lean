/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepCanonical

@[expose] public section

/-! A hidden record has no qualifying slot or payment inside a higher call. Both registers are constant across the whole run. -/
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


variable {c : ℚ}

structure Mute (T : Schedule X m) (L : Scene ι) (R c : ℚ) (w : ι → ℕ) (l u : ℕ) : Prop where
  stop : u < m
  silent : ∀ j ∈ L.F, X.height j < c → ∀ t, l ≤ t → t ≤ u → ¬L.Qualifier T R j t
  paid : ∀ j ∈ L.F, X.height j < c → w j < l ∨ u < w j

omit [DecidableEq ι] in
theorem High.mute (hh : L.High T R l u (level a g)) (hm : u < m) (hp : L.Physical X R)
    (hw : L.Witnesses T R w) : L.Mute T R (cutoff a g) w l u :=
  ⟨hm,fun _ _ hj _ hl hu => hidden_qualifier hp hj (hh _ hl hu),
    fun _ hj hx => hh.excludes ((hw.floor _ hj).2.1.trans_lt (hidden_old hp hj hx))⟩

namespace Mute
variable (h : L.Mute T R c w l u)
include h
omit [DecidableEq ι] in
theorem born (hj : j ∈ L.F) (hx : X.height j < c) (hb : L.firstSlot T R j ≤ u+1) :
    L.firstSlot T R j ≤ l := by
  by_contra! h'
  exact h.silent j hj hx _ (show l ≤ L.firstSlot T R j - 1 by omega) (by omega)
    ((start_spec (Signal.correct (L.Qualifier T R j) m (T.first j))).2.1
      (show 0 < L.firstSlot T R j by omega))

omit [DecidableEq ι] in
theorem dies (hj : j ∈ L.F) (hx : X.height j < c) (hd : l ≤ L.afterSlot T R j) :
    u < L.afterSlot T R j := by
  by_contra! h'
  exact h.silent j hj hx _ hd h'
    ((stop_spec (show T.last j + 1 ≤ m from T.ends _)
      (Signal.correct (L.Qualifier T R j) _ _)).2.2.1 (h'.trans_lt h.stop))

omit [DecidableEq ι] in
theorem scan (hj : j ∈ L.F) (hx : X.height j < c) (hl : l ≤ t) (hu : t ≤ u+1) :
    Signal.scan (L.Qualifier T R j) m l = Signal.scan (L.Qualifier T R j) m t := by
  induction t,hl using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hh := Nat.le_of_succ_le_succ hu
    exact (ih (by omega)).trans (((Signal.correct _ _ _).joins (Signal.correct _ _ _)
      (hh.trans_lt h.stop)).eq (h.silent _ hj hx _ ht hh))

end Mute

def Ongoing.steady (o : Ongoing ι) : Crossing ι := ⟨o.tag,o.state,o.state⟩

def carry (X : Instance ι) (c : ℚ) (p b : Fence ι) :=
  ((p.floor ∪ b.floor).filter fun z => X.height z.tag.id < c).image Ongoing.steady

def sideLoad (T : Schedule X m) (L : Scene ι) (R : ℚ) (w : ι → ℕ) (x c : ℚ) (l u : ℕ) :=
  carry X c (L.gate T R w x l) (L.gate T R w x (u+1))

namespace Mute
variable (h : L.Mute T R c w l u)
include h

omit [DecidableEq ι] in
theorem steady (hj : j ∈ L.F) (hx : X.height j < c) (hl : l ≤ t) (hu : t ≤ u)
    (hs : l ≤ s) (hs' : s ≤ u+1) :
    (L.token T R w j s).steady = L.crossing T R j (w j) t := by
  dsimp only [token,Ongoing.steady,crossing]
  rw [← h.scan hj hx hs hs',← h.scan hj hx hl (by omega),← h.scan hj hx
    (show l ≤ t+1 by omega) (by omega)]

theorem carries (hw : L.Witnesses T R w) (hl : l ≤ t) (hu : t ≤ u) :
    f ∈ L.sideLoad T R w x c l u ↔
      f ∈ (L.projection T R w x t).floor ∧ X.height f.tag.id < c := by
  constructor
  · intro hf
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hf
    obtain ⟨ho,hx⟩ := mem_filter.mp ho
    rcases mem_union.mp ho with ho|ho <;> obtain ⟨j,⟨hj,hb,hd,hx'⟩,rfl⟩ := gate_floor.mp ho
    · exact ⟨projection_floor.mpr ⟨j,hj,⟨hb.le.trans hl,hu.trans_lt (h.dies hj hx hd.le)⟩,
        hx',(h.steady hj hx hl hu le_rfl (by omega)).symm⟩,hx⟩
    exact ⟨projection_floor.mpr ⟨j,hj,⟨(h.born hj hx hb.le).trans hl,
      (show t ≤ u+1 by omega).trans_lt hd⟩,hx',(h.steady hj hx hl hu (by omega) le_rfl).symm⟩,hx⟩
  rintro ⟨hf,hx⟩
  obtain ⟨j,hj,he,hx',rfl⟩ := projection_floor.mp hf
  have hh := extended_here L R (hw.floor j hj).1
  rcases h.paid j hj hx with hp|hp
  · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_union_left _
      (gate_floor.mpr ⟨j,⟨hj,hh.1.trans_lt hp,hl.trans_lt he.2,hx'⟩,rfl⟩),hx⟩,
      h.steady hj hx hl hu le_rfl (by omega)⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_union_right _
    (gate_floor.mpr ⟨j,⟨hj,Nat.lt_succ_iff.mpr (he.1.trans hu),
      (show u+1 ≤ w j from hp).trans_lt hh.2,hx'⟩,rfl⟩),hx⟩,h.steady hj hx hl hu (by omega) le_rfl⟩

end Mute

end Scene
end SAP.Quantitative.Saturation
