/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotTrial
public import SAP.CellsBundlesMarks

@[expose] public section

/-!
# Exact assignments to a fixed number of lanes

Every admissible job has height between half a lane (exclusive)
and a full lane. Reserving one lane per job in the marked network
is exact. Fractional cells of half the lane width cannot take any
permitted job, so the resulting solver uses only reservations.
-/
namespace SAP.Quantitative.Path.Slots.Trial
open Finset Cells
variable {ι E : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (P : Trial ι E m) (k : ℕ) (lo h : ℚ)

def filterLane (X : Instance ι) (P : Trial ι E m) (h : ℚ) : Trial ι E m :=
  { P with permit := fun i =>
      P.permit i && decide (h/2 < X.height i ∧ X.height i ≤ h) }

def bundles (ι : Type) (m k : ℕ) : Bundles (Label ι m) (Fin k) k where
  choices _ := List.finRange k
  covers _ a b := decide (a = b)

def position (c : Fin k) := lo+c.val*h

def laneBoard := cells T k (position k lo h) (fun _ => h/2)
def laneMarks := marks T (filterLane X P h) k

structure Lanes (X : Instance ι) (k : ℕ) (lo h : ℚ) : Prop where
  bottom : 0 ≤ lo
  pos : 0 < h
  top : lo + (k:ℚ)*h ≤ X.capacity

variable {k lo h} {c d : Fin k}

theorem Lanes.range (b : Lanes X k lo h) (c : Fin k) :
    lo ≤ position k lo h c ∧ position k lo h c + h ≤ lo + (k:ℚ)*h := by
  have hc : (c.val:ℚ)+1 ≤ k := by exact_mod_cast c.isLt
  unfold position
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) b.pos.le),
    by linarith only [mul_le_mul_of_nonneg_right hc b.pos.le]⟩

theorem Lanes.sep (b : Lanes X k lo h) (he : c < d) :
    position k lo h c + h ≤ position k lo h d := by
  have hc : (c.val:ℚ)+1 ≤ d.val := by exact_mod_cast he
  unfold position
  linarith only [mul_le_mul_of_nonneg_right hc b.pos.le]

theorem Lanes.bounds (b : Lanes X k lo h) : (laneBoard T k lo h).Bounds := by
  refine ⟨fun _ => half_pos b.pos,fun c => b.bottom.trans (b.range c).1,?_,?_⟩
  · intro c
    exact (add_le_add_right (half_le_self b.pos.le) _).trans ((b.range c).2.trans b.top)
  · intro c d ne
    rcases lt_or_gt_of_ne ne with he | he
    · exact Or.inl ((add_le_add_right (half_le_self b.pos.le) _).trans (b.sep he))
    · exact Or.inr ((add_le_add_right (half_le_self b.pos.le) _).trans (b.sep he))

theorem takes {i : Label ι m} {a : Option (Fin k)} :
    (bundles ι m k).takes i a c ↔ a = some c := by
  cases a <;> simp [Bundles.takes,bundles]

variable {T P} {es : List E} {i : ι}

theorem lane_offered :
    (laneMarks T P k h).offered es (orig i) c ↔
      (Eligible T P es i ∧ h/2 < X.height i ∧ X.height i ≤ h) := by
  rw [laneMarks,allowed]
  simp only [Eligible,filterLane,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem lane_prize (T : Schedule X m) (P : Trial ι E m) (k : ℕ) (h : ℚ)
    (e : Option E) (es : List E) : (laneMarks T P k h).prize e es = P.prize e es := by
  induction es generalizing e with
  | nil => rfl
  | cons f es ih => rw [Cells.Marks.prize,prize,ih]; rfl

variable [LinearOrder ι] [Fintype ι]

def extract (lo h : ℚ) (b : Bundles.Result (Label ι m) (Fin k) E k) : Result ι E :=
  ⟨b.route,⟨assigned (back b.bundle),fun i =>
    (back b.bundle i).elim 0 (position k lo h)⟩⟩

variable {b : Bundles.Result (Label ι m) (Fin k) E k}
    (hb : (laneMarks T P k h).JointValid (laneBoard T k lo h) (bundles ι m k) b)
include hb

omit [LinearOrder ι] in
theorem no_cells (j : Label ι m) : b.cell j = none := by
  cases he : b.cell j with
  | none => rfl
  | some c =>
    have hp := (hb.permission j c he).1
    rcases Slots.cases j with ⟨i,rfl⟩|⟨t,rfl⟩
    · have h₁ := (lane_offered.mp hp).2.1
      have h₂ : X.height i ≤ h/2 := le_of_add_le_add_left
        ((add_le_add_left (hb.bounds _ _ he).1 (X.height i)).trans (hb.bounds _ _ he).2)
      exact (h₁.not_ge h₂).elim
    · exact (dummy T _ _ _ _ _ hp).elim

omit [LinearOrder ι] in
theorem extraction_value :
    (data T).value (assigned b.bundle) + (data T).value (assigned b.cell) =
      X.value (extract lo h b).body.tasks := by
  have hd : ∀ t, b.bundle (point t) = none := by
    intro t
    cases he : b.bundle (point t) with
    | none => rfl
    | some c => exact (dummy T _ _ _ t c (hb.exactFit.allow _ _ (takes.mpr he))).elim
  have he : assigned b.cell = ∅ := by ext; simp [assigned,no_cells hb]
  rw [he,assigned_eq hd,value,show (data T).value ∅ = 0 by simp [Instance.value],add_zero]
  rfl

omit [LinearOrder ι] in
theorem extraction_info (hi : i ∈ (extract lo h b).body.tasks) :
    ∃ c, b.bundle (orig i) = some c ∧ (extract lo h b).body.addr i = position k lo h c ∧
      Eligible T P b.route i ∧ X.height i ≤ h := by
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hi).2
  have he : b.bundle (orig i) = some c := hc
  have hh := lane_offered.mp (hb.exactFit.allow _ c (takes.mpr he))
  exact ⟨c,he,by simp [extract,back,he],hh.1,hh.2.2⟩

omit [LinearOrder ι] in
theorem extraction_valid (hl : Lanes X k lo h) :
    Valid T P lo (k*h) (extract lo h b) := by
  have bounds (i : ι) (hi : i ∈ (extract lo h b).body.tasks) :
      lo ≤ (extract lo h b).body.addr i ∧
      (extract lo h b).body.addr i + X.height i ≤ lo + (k:ℚ)*h := by
    obtain ⟨c,_,he,_,hh⟩ := extraction_info hb hi
    rw [he]
    exact ⟨(hl.range c).1,(add_le_add_right hh _).trans (hl.range c).2⟩
  refine ⟨hb.sequence,?_,?_,bounds⟩
  · intro i hi
    obtain ⟨_,_,_,hp,_⟩ := extraction_info hb hi
    exact hp
  · constructor
    · exact fun i hi => Rat.cast_nonneg.mpr (hl.bottom.trans (bounds i hi).1)
    · intro i hi
      rw [← Rat.cast_add,Rat.cast_le]
      exact (bounds i hi).2.trans hl.top
    · intro i hi j hj ne hm
      obtain ⟨c,hc,he,_,hu⟩ := extraction_info hb hi
      obtain ⟨d,hd,hf,_,hv⟩ := extraction_info hb hj
      have hne : c ≠ d := by
        rintro rfl
        exact hb.exactFit.distinct _ _ (fun h => ne (orig.injective h)) ((meet T i j).mpr hm)
          c (takes.mpr hc) (takes.mpr hd)
      rw [he,hf,← Rat.cast_add,← Rat.cast_add,Rat.cast_le,Rat.cast_le]
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact Or.inl ((add_le_add_right hu _).trans (hl.sep hh))
      · exact Or.inr ((add_le_add_right hv _).trans (hl.sep hh))

end SAP.Quantitative.Path.Slots.Trial
