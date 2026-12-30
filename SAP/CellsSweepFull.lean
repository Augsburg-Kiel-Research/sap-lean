/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepStrip

@[expose] public section

/-! A complete path selects each explicit name once. Its immutable label can always be recovered at its first actual slot. -/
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


structure Full (T : Schedule X m) (R : ℚ) (M : Menu ι) (q : ℕ → Frame ι) : Prop
    extends Strip T R M q 0 (m-1) where
  start : 0 < m → (q 0).previous = none
  stop : 0 < m → (q (m-1)).following = none

namespace Full
variable (h : Full T R M q)

include h

theorem date (ht : t < m) : (q t).t = t := h.dated _ (Nat.zero_le _) (by omega)

theorem check (ht : t < m) : (q t).Valid T R M := h.checked _ (Nat.zero_le _) (by omega)

theorem pick_tall (ht : t < m) (hd : d ∈ (q t).tall) (hh : Here T d.id s) :
    d ∈ (q s).tall :=
  h.tall (Nat.zero_le _) (by omega) hd (Nat.zero_le _)
    (Nat.le_sub_one_of_lt (hh.2.trans_lt (T.ends _))) hh

theorem pick_floor (ht : t < m) (hf : f ∈ (q t).floor) (hh : Here T f.tag.id s) :
    ∃ z ∈ (q s).floor, z.tag = f.tag := by
  have hh' := (h.check ht).floor _ hf
  exact h.floor (Nat.zero_le _) (by omega) hf (Nat.zero_le _)
    (Nat.le_sub_one_of_lt (hh.2.trans_lt (T.ends _))) (hh'.born.trans hh.1)
    (hh.2.trans_lt hh'.dies.1)

theorem same_tall {d' : TallTag ι} (ht : t < m) (hd : d ∈ (q t).tall)
    (hs : s < m) (hd' : d' ∈ (q s).tall) (he : d.id = d'.id) : d = d' := by
  have hh := ((h.check hs).tall _ hd').here
  rw [h.date hs,←he] at hh
  exact card_le_one.mp (h.check hs).single _ (h.pick_tall ht hd hh) _ hd'

theorem same_floor (ht : t < m) (hf : f ∈ (q t).floor)
    (hs : s < m) (hz : z ∈ (q s).floor) (he : f.tag.id = z.tag.id) : f.tag = z.tag := by
  have hh : Here T f.tag.id (T.first f.tag.id) := ⟨le_rfl,T.length _⟩
  have hh' : Here T z.tag.id (T.first f.tag.id) := by rw [←he]; exact hh
  obtain ⟨f',hf',ef⟩ := h.pick_floor ht hf hh
  obtain ⟨z',hz',ez⟩ := h.pick_floor hs hz hh'
  have e := ((h.check ((T.length _).trans_lt (T.ends _))).stacked _ hf' _ hz').1
    (by rw [ef,ez,he])
  exact ef.symm.trans ((congrArg Crossing.tag e).trans ez)

theorem distinct (ht : t < m) (hd : d ∈ (q t).tall)
    (hs : s < m) (hf : f ∈ (q s).floor) : f.tag.id ≠ d.id := by
  intro he
  have hh := ((h.check ht).tall _ hd).here
  rw [h.date ht,←he] at hh
  obtain ⟨z,hz,ez⟩ := h.pick_floor hs hf hh
  exact ((h.check ht).fits _ hd _ hz).different (by rw [ez,he])

end Full

structure Wired (T : Schedule X m) (R : ℚ) (M : Menu ι) (q : ℕ → Frame ι)
    (L : Scene ι) (w : ι → ℕ) : Prop extends Full T R M q where
  type : L.κ = M.κ
  tests : L.query = M.query
  tall_here : ∀ t, t < m → ∀ d ∈ (q t).tall, L.TallAt T t d.id ∧ L.tallTag d.id (w d.id) = d
  tall_used : ∀ i ∈ L.H, ∃ t, t < m ∧ ∃ d ∈ (q t).tall, d.id = i
  floor_here : ∀ t, t < m → ∀ f ∈ (q t).floor, f.tag.id ∈ L.F ∧
    f.tag.label = L.floor f.tag.id ∧ f.tag.witness = w f.tag.id
  floor_used : ∀ i ∈ L.F, ∃ t, t < m ∧ ∃ f ∈ (q t).floor, f.tag.id = i

theorem Full.wired [Fintype ι] (h : Full T R M q) (side : Bool) :
    ∃ L w, L.a = side ∧ Wired T R M q L w := by
  classical
  let H := univ.filter fun i => ∃ t, t < m ∧ ∃ d ∈ (q t).tall, d.id = i
  let F := univ.filter fun i => ∃ t, t < m ∧ ∃ f ∈ (q t).floor, f.tag.id = i
  have hs : ∀ i : ι, ∃ d : TallTag ι, ∀ t, t < m → ∀ z ∈ (q t).tall, z.id = i → d = z := by
    intro i
    by_cases hi : i ∈ H
    · obtain ⟨t,ht,d,hd,he⟩ := (mem_filter.mp hi).2
      exact ⟨d,fun s hs z hz e => h.same_tall ht hd hs hz (he.trans e.symm)⟩
    exact ⟨⟨i,⟨0,0,0⟩,0⟩,fun t ht d hd he => False.elim
      (hi (mem_filter.mpr ⟨mem_univ _,t,ht,d,hd,he⟩))⟩
  have hf : ∀ i : ι, ∃ f : FloorTag ι, ∀ t, t < m → ∀ z ∈ (q t).floor, z.tag.id = i → f = z.tag := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨t,ht,f,hf,he⟩ := (mem_filter.mp hi).2
      exact ⟨f.tag,fun s hs z hz e => h.same_floor ht hf hs hz (he.trans e.symm)⟩
    exact ⟨⟨i,⟨0,0,0⟩,0,0,0,⟨none,none⟩,⟨none,none⟩⟩,fun t ht f hf he => False.elim
      (hi (mem_filter.mpr ⟨mem_univ _,t,ht,f,hf,he⟩))⟩
  choose D hD using hs
  choose G hG using hf
  let L : Scene ι := ⟨side,H,F,fun i => (D i).label.main,fun i => (D i).label.band,
    fun j => (G j).label.bottom,fun j => (G j).label.edge,fun i => (D i).label.v,
    fun j => (G j).label.u,M.κ,M.query⟩
  let w := fun i => if i ∈ H then (D i).witness else (G i).witness
  refine ⟨L,w,rfl,h,rfl,rfl,?_,fun i hi => (mem_filter.mp hi).2,?_,fun i hi => (mem_filter.mp hi).2⟩
  · intro t ht d hd
    have hh : d.id ∈ H := mem_filter.mpr ⟨mem_univ _,t,ht,d,hd,rfl⟩
    have ha := ((h.check ht).tall _ hd).here
    rw [h.date ht] at ha
    refine ⟨⟨hh,ha⟩,?_⟩
    change TallTag.mk d.id (D d.id).label (w d.id) = d
    rw [show w d.id = (D d.id).witness from ite_eq_left hh,hD _ t ht d hd rfl]
  intro t ht f hf'
  have hh : f.tag.id ∉ H := by
    intro hi
    obtain ⟨s,hs,d,hd,e⟩ := (mem_filter.mp hi).2
    exact h.distinct hs hd ht hf' e.symm
  refine ⟨mem_filter.mpr ⟨mem_univ _,t,ht,f,hf',rfl⟩,?_,?_⟩
  · change f.tag.label = (G f.tag.id).label
    rw [hG _ t ht f hf' rfl]
  rw [show w f.tag.id = (G f.tag.id).witness from ite_eq_right hh,hG _ t ht f hf' rfl]

end Scene
end SAP.Quantitative.Saturation
