/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadEntry

@[expose] public section

/-!
# Capped addition at a dissection cell

Count the new reservations at the middle child only. The count
there is capped by that child's width, whether or not its own
recursive solution fills it.
-/
namespace SAP.Quantitative.Trim.Broad.Trial
open Finset
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] (T : Trial ι σ W)

def charge (Q : Cell) (S : Stock ι) (k : ℕ) :=
  min ⌊(Q.t-Q.s)/T.unit⌋₊ (k+S.jobs.sum (coupon T.X T.j))

def combine (Q : Cell) (a b c d : σ) (e f g : Entry ι W) : Entry ι W :=
  let S := T.localJobs Q a b c d
  ⟨T.D.join e.x (T.D.join f.x g.x),(e.S.join (f.S.join g.S)).join S,
    min (budget ι) (e.k+T.charge Q S f.k+g.k)⟩

variable {T} {Q : Cell} {S : Stock ι} {a b c d : σ} {e f g : Entry ι W}

omit [LinearOrder ι] in
theorem charge_bound (Q : Cell) (S : Stock ι) (k : ℕ) :
    T.charge Q S k * T.unit ≤ Q.t - Q.s ∧
    T.charge Q S k * T.unit ≤ k*T.unit + S.jobs.sum T.X.height := by
  have hp : 0 < T.unit := mesh_pos _ _
  constructor
  · rw [← le_div_iff₀ hp]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le
      (div_nonneg (sub_nonneg.mpr Q.st.le) hp.le))
  · have hh := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℚ) |>.mpr
        (show T.charge Q S k ≤ k + S.jobs.sum (coupon T.X T.j) from min_le_right _ _)) hp.le
    rw [Nat.cast_add,add_mul] at hh
    have hg := coupon_sum T.X S.jobs T.j
    change 8 * (_ * T.unit) ≤ _ at hg
    have h₀ : 0 ≤ S.jobs.sum T.X.height := sum_nonneg fun i _ => (T.X.pos i).le
    linarith only [hh,hg,h₀]

theorem Valid.combine (he : T.Valid Q.l Q.s a b e) (hf : T.Valid Q.s Q.t b c f)
    (hg : T.Valid Q.t Q.r c d g) :
    T.Valid Q.l Q.r a d (T.combine Q a b c d e f g) := by
  have h₁ := hf.join hg Q.st.le Q.tr.le
  have h₂ := he.join h₁ Q.ls.le (Q.st.trans Q.tr).le
  refine ⟨h₂.path,min_le_left _ _,fun h =>
    (h₂.tickets h).join (local_booked he hf hg),?_⟩
  intro h F hF
  have h₃ := h.left h₁.path (Q.st.trans Q.tr).le
  have h₄ := h.right he.path Q.ls.le
  have h₅ := h₄.left hg.path Q.tr.le
  have h₆ := h₄.right hf.path Q.st.le
  let S := T.localJobs Q a b c d
  have hd : Disjoint (e.S.join (f.S.join g.S)).jobs S.jobs := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have ht : T.test i Q.s b := (mem_filter.mp hj).2.2.2.1
    have hu : T.test i Q.t c := (mem_filter.mp hj).2.2.2.2.1
    rcases mem_union.mp hi with hi|hi
    · exact (he.tickets h₃ _ hi).last ht
    rcases mem_union.mp hi with hi|hi
    · exact (hf.tickets h₅ _ hi).first ht
    · exact (hg.tickets h₆ _ hi).first hu
  have hd' : Disjoint f.S.jobs S.jobs := hd.mono_left
    (subset_union_left.trans subset_union_right)
  have he' : Disjoint e.S.jobs (f.S.join g.S).jobs := (he.tickets h₃).disjoint (h₁.tickets h₄) he.path h₁.path h
  have hf' := (hf.tickets h₅).disjoint (hg.tickets h₆) hf.path hg.path h₄
  have hc := charge_bound (T := T) Q S f.k
  have hm := (hf.funds h₅).local hd' (fun _ _ => ⟨rfl,rfl⟩) hc.1 hc.2 F hF
  rw [Stock.bill_join hd'] at hm
  change (min (budget ι) (e.k + T.charge Q S f.k + g.k) : ℕ) * T.unit ≤
    F Q.r - F Q.l + ((e.S.join (f.S.join g.S)).join S).bill T.X F
  rw [Stock.bill_join hd,Stock.bill_join he',Stock.bill_join hf']
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
    (mesh_pos T.X T.j).le) ?_
  rw [Nat.cast_add,Nat.cast_add]
  have hl := he.funds h₃ F hF
  have hr := hg.funds h₆ F hF
  unfold value at hl hr
  unfold unit at hl hr hm ⊢
  linarith only [hm,hl,hr]

end SAP.Quantitative.Trim.Broad.Trial
