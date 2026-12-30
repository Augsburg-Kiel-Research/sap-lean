/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxBands

@[expose] public section

/-!
# Pointwise boxing of unit requests

For every finite list of labels, the output groups partition its occurrences.
The load of the group hulls satisfies the bound at every rational time. With
distinct input labels and heights at most one, the fixed internal addresses
give a feasible placement in each group.
-/

namespace DSA.Box

variable {ι : Type} {X : Instance ι} {b s R : ℕ} {xs : List ι}

/-- Explicit additive loss in units. Here m = b s², and
budget m = 2m (10 + 2 floor(log₂ m)). -/
def loss (b s : ℕ) := 3 * budget (b*s*s) + b

theorem loss_le (hb : 0 < b) (hs : 0 < s) : loss b s ≤ 73*b^2*s^4 := by
  let m := b*s*s
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hb hs) hs
  have h₁ := budget_le hm
  have h₂ : b ≤ m :=
    (Nat.le_mul_of_pos_right _ hs).trans (Nat.le_mul_of_pos_right _ hs)
  have h₃ : m ≤ m*m := Nat.le_mul_of_pos_right _ hm
  calc
    loss b s = 3 * budget m + b := rfl
    _ ≤ 73*(m*m) := by rw [Nat.mul_assoc] at h₁; omega
    _ = _ := by unfold m; ring

/-- A placement using one fixed row for each label in a group. -/
theorem Room.fits (h : Room X b xs) (hd : xs.Nodup) (hu : ∀ i ∈ xs, X.height i ≤ 1) :
    (batchInstance X xs).Feasible b := by
  obtain ⟨_,f,hb,hf⟩ := h
  let c := fun i : Fin xs.length => f (xs.get i)
  have top (i : Fin xs.length) :
      (c i : ℝ) + (batchInstance X xs).height i ≤ (c i : ℝ) + 1 := by
    apply add_le_add_right
    have h := hu _ (List.get_mem xs i)
    change (X.height _ : ℝ) ≤ 1
    exact_mod_cast h
  refine ⟨fun i => (c i : ℝ),Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    apply (top i).trans
    have h : c i < b := hb _ (List.get_mem xs i)
    exact_mod_cast Nat.succ_le_of_lt h
  · intro i j hij hm
    have hne : c i ≠ c j := hf _ (List.get_mem xs i) _ (List.get_mem xs j)
      (fun he => hij (hd.get_inj_iff.mp he)) hm
    rcases lt_or_gt_of_ne hne with h | h
    · left
      apply (top i).trans
      exact_mod_cast Nat.succ_le_of_lt h
    · right
      apply (top j).trans
      exact_mod_cast Nat.succ_le_of_lt h

theorem short_room [DecidableEq ι] (X : Instance ι) (h : 0 < xs.length ∧ xs.length ≤ b) :
    Room X b xs :=
  ⟨List.length_pos_iff.mp h.1,fun i => xs.idxOf i,
    fun _ hi => (List.idxOf_lt_length_iff.mpr hi).trans_le h.2,
    fun _ hi _ _ hij _ e => hij ((List.idxOf_inj hi).mp e)⟩

theorem Low.boxes [DecidableEq ι] {c : ι → ℕ} (h : Low X R xs.toFinset c) (hb : 0 < b) :
    ∃ boxes, Bands X b c xs boxes ∧
      ∀ t, committed X b t boxes ≤ units (active X t) xs + (3*R + b) := by
  let n := (xs.map c).sum + 1
  have hc : ∀ i ∈ xs, c i / b < n := by
    intro i hi
    have hsum : c i ≤ (xs.map c).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hsum)
  obtain ⟨boxes,hh⟩ := make_bands (X := X) hb n
    (fun i hi j hj => h.proper i (List.mem_toFinset.mpr hi) j (List.mem_toFinset.mpr hj)) hc
  refine ⟨boxes,hh,?_⟩
  intro t
  let M := units (active X t) xs + 3*R
  have ha : (here X xs.toFinset t).card ≤ units (active X t) xs := by
    have he : here X xs.toFinset t = (xs.filter (active X t)).toFinset := by
      ext i
      simp [here,active]
    rw [he]
    exact List.toFinset_card_le _
  have hn := hh.count t (M / b + 1) (fun i hi hit => by
    have hlow := h.bound i (List.mem_toFinset.mpr hi) t hit
    have hm : c i ≤ M := by unfold M; omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm))
  exact (Nat.mul_le_mul_left b hn).trans (by
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.mul_div_le M b) _)

/-- Partition, internal addresses, and pointwise control of the output load. -/
structure UnitBoxes (X : Instance ι) (b s : ℕ) (xs : List ι) (boxes : List (List ι)) : Prop where
  perm : boxes.flatten.Perm xs
  room : ∀ ys ∈ boxes, Room X b ys
  load : ∀ t, s * committed X b t boxes ≤
    (s+2) * units (active X t) xs + s * loss b s

/-- Unit boxing without a hypothesis on the peak, slot count, or input length. -/
theorem unit_boxes (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    ∃ boxes, UnitBoxes X b s xs boxes := by
  classical
  obtain ⟨g,c,hg,hc⟩ := assign X hb hs xs
  obtain ⟨aux,ha,hload⟩ := hc.boxes hb
  refine ⟨aux ++ g.ordinary,⟨?_,?_,?_⟩⟩
  · rw [List.flatten_append]
    exact (ha.perm.append_right _).trans hg.perm
  · intro ys hy
    exact (List.mem_append.mp hy).elim (ha.room ys) (fun h => short_room X (hg.sized ys h))
  · intro t
    have he : committed X b t (aux ++ g.ordinary) =
        committed X b t aux + committed X b t g.ordinary := by
      simp only [committed, units_append, Nat.mul_add]
    rw [he]
    have h₁ := hg.load t
    have h₂ := Nat.mul_le_mul_left s (hload t)
    unfold loss
    simp only [Nat.mul_add] at h₁ h₂ ⊢
    omega

theorem UnitBoxes.internal {boxes : List (List ι)} (h : UnitBoxes X b s xs boxes)
    (hd : xs.Nodup) (hu : ∀ i ∈ xs, X.height i ≤ 1) {ys : List ι} (hy : ys ∈ boxes) :
    (batchInstance X ys).Feasible b := by
  have hsub := List.sublist_flatten_of_mem hy
  exact (h.room ys hy).fits (hsub.nodup (h.perm.nodup_iff.mpr hd))
    (fun i hi => hu i (h.perm.mem_iff.mp (hsub.subset hi)))

end DSA.Box
