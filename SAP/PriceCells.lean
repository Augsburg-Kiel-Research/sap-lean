/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceSpace

@[expose] public section

/-! All cells of one price window have the same width. An explicit task
reserves consecutive cells on its own side. -/
namespace SAP.Quantitative.Price
open Finset
abbrev Cell (t : ℕ) := Fin (count t)
abbrev Place (t : ℕ) := Bool × Cell t
abbrev Bundle (t : ℕ) := Bool × Cell t × Cell t

variable {t : ℕ} (p : ℚ)
def start (c : Cell t) := margin*p + c.val*width t p
def stop (c : Cell t) := start p c + width t p
def uses (b : Bundle t) (u : Place t) :=
  u.1 = b.1 ∧ start p b.2.1 < stop p u.2 ∧ start p u.2 < stop p b.2.2
instance (b : Bundle t) (u : Place t) : Decidable (uses p b u) := by unfold uses; infer_instance

variable {p} {i j : Cell t} {b : Bundle t} {u : Place t}
theorem forward (hp : 0 < p) (i : Cell t) : start p i < stop p i :=
  lt_add_of_pos_right _ (wd _ hp)

theorem interval (hp : 0 < p) (i : Cell t) : margin*p ≤ start p i ∧ stop p i ≤ 4*K*p := by
  have hw := wd t hp
  have hi : (i.val:ℚ)+1 ≤ count t := by exact_mod_cast i.isLt
  have hm := mul_le_mul_of_nonneg_right (show margin ≤ 2*K by linarith only [msmall,kbig]) hp.le
  unfold stop start
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith only [hm,span t p,mul_le_mul_of_nonneg_right hi hw.le]⟩

theorem ordered (hp : 0 < p) (h : i < j) : stop p i ≤ start p j := by
  have hi : (i.val:ℚ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold stop start
  linarith only [mul_le_mul_of_nonneg_right hi (wd t hp).le]

theorem separate (hp : 0 < p) (h : i ≠ j) : stop p i ≤ start p j ∨ stop p j ≤ start p i :=
  (lt_or_gt_of_ne h).imp (ordered hp) (ordered hp)

theorem inside (hp : 0 < p) (h : uses p b u) :
    start p b.2.1 ≤ start p u.2 ∧ stop p u.2 ≤ stop p b.2.2 := by
  constructor
  · rcases eq_or_ne b.2.1 u.2 with he|he
    · exact he ▸ le_rfl
    · exact (forward hp _).le.trans ((separate hp he).resolve_right h.2.1.not_ge)
  · rcases eq_or_ne u.2 b.2.2 with he|he
    · exact he ▸ le_rfl
    · exact ((separate hp he).resolve_right h.2.2.not_ge).trans (forward hp _).le

theorem locate (t : ℕ) {x : ℝ} (hp : 0 < p) (hl : (margin:ℝ)*p ≤ x)
    (hu : x < (margin:ℝ)*p+2*K*p) :
    ∃ c : Cell t, (start p c:ℝ) ≤ x ∧ x < stop p c := by
  let w := (width t p:ℝ)
  let y := (x-(margin:ℝ)*p)/w
  have hw : 0 < w := Rat.cast_pos.mpr (wd _ hp)
  have he : (count t:ℝ)*w = 2*K*p := by
    simpa [w] using congrArg (fun z : ℚ => (z:ℝ)) (span t p)
  have h := (le_div_iff₀ hw).mp (Nat.floor_le (show 0 ≤ y from div_nonneg (sub_nonneg.mpr hl) hw.le))
  have g : (⌊y⌋₊:ℝ) < count t :=
    lt_of_mul_lt_mul_right (by rw [he]; linarith only [h,hu]) hw.le
  let c : Cell t := ⟨⌊y⌋₊,by exact_mod_cast g⟩
  have hh : x-(margin:ℝ)*p < (⌊y⌋₊+1:ℝ)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one y)
  refine ⟨c,?_⟩
  simp only [stop,start,c,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
  unfold w at h hh
  constructor <;> linarith

end SAP.Quantitative.Price
