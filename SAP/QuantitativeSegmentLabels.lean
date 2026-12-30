/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentRoute

@[expose] public section

/-!
# Labelling sweep edges by dyadic levels

A zero announcement receives a sentinel level small enough that
its band cannot contain any task. This also handles empty instances
and arbitrarily small positive input heights.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
variable {ι : Type} [Fintype ι] {X : Instance ι}

def scales (X : Instance ι) :=
  insert (Tiny.level X.capacity) (univ.image fun i => Tiny.level (X.height i))

def sentinel (X : Instance ι) := (scales X).min' (insert_nonempty _ _)

def tag (X : Instance ι) (w : ℚ) := if 0 < w then Tiny.level w else sentinel X

theorem sentinel_small (X : Instance ι) (i : ι) : Tiny.pow2 (sentinel X) ≤ X.height i :=
  (Tiny.mono.monotone (min'_le _ _
    (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))).trans (Tiny.bracket (X.pos _)).1

theorem tag_floor {w : ℚ} (h : w ≤ X.capacity) : 0 ≤ Bands.lo X (tag X w) := by
  apply sub_nonneg.mpr
  unfold tag
  split
  next hw => exact (Tiny.bracket hw).1.trans h
  next => exact (Tiny.mono.monotone (min'_le (scales X) (Tiny.level X.capacity) (mem_insert_self _ _))).trans
            (Tiny.bracket X.cap_pos).1

theorem tag_room {w : ℚ} {i : ι} {n : ℤ} (h : X.height i ≤ Bands.size n)
    (ht : n ≤ tag X w) : Tiny.pow2 n ≤ w := by
  apply (Tiny.mono.monotone ht).trans
  unfold tag at *
  split at ht
  next hw => rw [ite_eq_left hw]; exact (Tiny.bracket hw).1
  next =>
    have hh := (Tiny.mono.monotone ht).trans (sentinel_small X i)
    unfold Bands.size at h
    linarith only [X.pos i,hh,h]

omit [Fintype ι] in
theorem level_le {x y : ℚ} (hx : 0 < x) (h : x ≤ y) : Tiny.level x ≤ Tiny.level y := by
  by_contra! hh
  have he := Tiny.mono.monotone (show Tiny.level y + 1 ≤ Tiny.level x by omega)
  rw [Tiny.succ] at he
  exact (Tiny.bracket (hx.trans_le h)).2.not_ge
    (he.trans ((Tiny.bracket hx).1.trans h))

variable [LinearOrder ι] {m : ℕ} (T : Schedule X m) (ok : ι → Bool)
    (items : Finset (Item ι)) (levels : Finset ℚ)

abbrev Node := {e // e ∈ edges T ok items levels}

theorem reward_bound (e : Node T ok items levels) :
    0 ≤ reward T e ∧ reward T e ≤ X.value univ := by
  have hs : Set.InjOn (idOf : Item ι → ι) (new T e) := by
    intro x hx y hy he
    exact by_contra fun ne => ((mem_filter.mp e.property).2.2.2.2.2
      _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne).1 he
  have he : X.value ((new T e).image idOf) = reward T e := by
    rw [Instance.value,sum_image hs]; rfl
  rw [← he]
  exact ⟨X.value_nonneg _,X.value_mono (subset_univ _)⟩

def layers : Layers T (Node T ok items levels) (Finset (Item ι)) where
  edges := (edges T ok items levels).attach.sort (· ≤ ·)
  all _ := (mem_sort _).mpr (mem_attach _ _)
  time e := ⟨time e.val,(mem_filter.mp e.property).2.1⟩
  src e := src T e.val
  dst e := dst T e.val
  tag e := tag X (level e.val)
  gain e := reward T e.val
  permit := ok
  reward := reward_bound T ok items levels

theorem layers_floor (e : Node T ok items levels) :
    0 ≤ Bands.lo X ((layers T ok items levels).tag e) :=
  tag_floor (X := X) (w := level e.val) (mem_filter.mp e.property).2.2.1

theorem table_size (g : Layers.Table ι (Node T ok items levels)) :
    ((layers T ok items levels).store g).length ≤
      (m * (levels.card * (1+items.card + items.card^2)) + 1)^2 := by
  rw [Layers.count]
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  change ((edges T ok items levels).attach.sort (· ≤ ·)).length ≤ _
  rw [length_sort,card_attach]
  exact edges_bound _ _ _ _

end SAP.Quantitative.Path.Sweep
