/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedCodes

@[expose] public section

/-! A simultaneous choice of all rounded comparisons, including both
sides of a tall rectangle and the slots attaining the minima. -/
namespace SAP.Mixed
open Finset Tiny Cells
open Quantitative.Cutoff (e)
open Quantitative.Path.Sweep (Here)
open Menu (tall Item amount cut gap address controls)

variable {ι : Type} [Fintype ι] {m : ℕ}

structure Plan (P : Classes ι) (T : Schedule P.X m) (rows : Answer ι) (y : ι → ℝ)
    (code : ι → Item P.X P.r m) (f : Fin m → Controls.Frame (Item P.X P.r m)) : Prop where
  layout : Layout P rows y
  drawn : Controls.Drawn T (owns P rows) code f
  owner : ∀ i, (code i).1 = i
  info : ∀ d i, owns P rows d i → Record P T rows y i (code i)

variable {P : Classes ι} {T : Schedule P.X m} {rows : Answer ι} {y : ι → ℝ}
    {code : ι → Item P.X P.r m} {f : Fin m → Controls.Frame (Item P.X P.r m)}

theorem Layout.plan [LinearOrder ι] (h : Layout P rows y) (T : Schedule P.X m) :
    ∃ code f, Plan P T rows y code f := by
  classical
  have hh (i : ι) : ∃ v : Item P.X P.r m, v.1 = i ∧
      ∀ d, owns P rows d i → Record P T rows y i v := by
    by_cases hn : ∃ d, owns P rows d i
    · obtain ⟨d,hd⟩ := hn
      obtain ⟨v,hv⟩ := h.record T hd
      exact ⟨v,hv.id,fun _ _ => hv⟩
    · exact ⟨(i,⟨P.r,mem_insert_self _ _⟩,⟨T.first i,(T.length i).trans_lt (T.ends _)⟩,
        ⟨0,Nat.zero_lt_succ _⟩),rfl,fun d hd => False.elim (hn ⟨d,hd⟩)⟩
  choose code hc he using hh
  obtain ⟨f,hf⟩ := Controls.draw T (owns P rows) code h.unique
  exact ⟨code,f,h,hf,hc,fun d i => he i d⟩

namespace Plan
variable (h : Plan P T rows y code f) {i j : ι} {t : Fin m} {d b : Bool}

include h

theorem active (hi : owns P rows d i) (ha : Here T i t.val) :
    f t d = some (code i) := h.drawn.get hi ha

theorem level_at (hi : owns P rows d i) (ha : Here T i t.val) :
    (controls T P.r h.layout.radius).levels (f t) d = measure P rows i := by
  rw [Controls.levels,h.active hi ha]
  exact (h.info _ _ hi).value

theorem width_at (hi : owns P rows d i) (ha : Here T i t.val) :
    (controls T P.r h.layout.radius).free (f t) d = gap d (code i) := by
  rw [Controls.free,h.active hi ha]
  exact min_eq_left ((h.info _ _ hi).offered _ hi).2

theorem gap_le (hi : owns P rows d i) : gap d (code i) ≤ P.r :=
  (((h.info _ _ hi).offered d hi).2.trans_eq (h.info _ _ hi).value).trans
    (h.layout.bounds hi).2

theorem upper (t : Fin m) (d : Bool) :
    (controls T P.r h.layout.radius).free (f t) d ≤ P.r := by
  unfold Controls.free
  cases he : f t d with
  | none => exact le_rfl
  | some v =>
    exact ((controls T P.r h.layout.radius).bound d v).trans
      ((controls T P.r h.layout.radius).top v)

theorem high_end (hi : owns P rows true i) :
    address true (code i) + P.X.height i = P.X.capacity - gap true (code i) := by
  rw [address,gap,h.owner]
  by_cases ht : tall P.X P.r i
  · have hm := (h.info _ _ hi).value.trans (tall_measured ((h.layout.tall_iff hi).mp ht))
    simp only [ht,not_true_eq_false,and_false,ite_false,and_self,ite_true,hm,Classes.residual]
    ring
  · simp [ht]; ring

theorem both (hi : i ∈ P.H) :
    gap false (code i) + P.X.height i + gap true (code i) = P.X.capacity := by
  have ho : owns P rows true i := Or.inl hi
  have hm := (h.info _ _ ho).value.trans (tall_measured hi)
  have ht := (h.layout.tall_iff ho).mpr hi
  simp [gap,h.owner,ht,hm,Classes.residual]
  ring

theorem witness (hi : owns P rows d i) (ha : Here T i t.val)
    (he : (code i).2.2.1.val = t.val) :
    amount (code i) = (controls T P.r h.layout.radius).scalar (f t) := by
  let C := controls T P.r h.layout.radius
  have hw := (h.info _ _ hi).witness
  rw [Fin.ext he] at hw
  rw [(h.info _ _ hi).value]
  have h₀ : C.levels (f t) d ≤ C.scalar (f t) := by
    cases d
    · exact le_max_left _ _
    · exact le_max_right _ _
  apply le_antisymm ((h.level_at (t := t) hi ha).ge.trans h₀)
  rcases hw.2 with hu|hu
  · rw [hu]
    exact C.scalar_le _
  · have hh (b) : C.levels (f t) b ≤ measure P rows i := by
      obtain ⟨j,hj,hj',he⟩ := hu b
      exact (h.level_at (t := t) hj hj').le.trans he
    exact max_le (hh false) (hh true)

end Plan
end SAP.Mixed
