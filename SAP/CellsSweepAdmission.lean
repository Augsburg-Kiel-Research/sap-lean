/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepOffer

@[expose] public section

/-! A run carries the upper name test until the next ordinary slot. The current visible list rules out a second explicit profit at arrival. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {L : Scene ι} {R : ℚ} {A B i j k : ι} {t : ℕ}

structure Block (ι : Type) where
  l : ℕ
  u : ℕ
  survey : Survey ι
deriving DecidableEq

def Ordinary (T : Schedule X m) (L : Scene ι) (R : ℚ) (x : ℚ) (t : ℕ) :=
  (∃ A, L.TallAt T t A) ∧ L.slack T R t < x

def Block.Correct (T : Schedule X m) (L : Scene ι) (R : ℚ) (a : ℕ) (g : ℤ)
    (z : Block ι) :=
  (L.High T R z.l z.u (level a g) ∧ z.survey.Sound T L R z.l z.u a g) ∨
    ((∀ t, z.l ≤ t → t ≤ z.u → ∀ A, ¬L.TallAt T t A) ∧ z.survey.tall = ∅)

theorem Block.Correct.answer {z : Block ι} {a : ℕ} {g : ℤ} (h : z.Correct T L R a g)
    (hp : L.Physical X R) (hs : L.query → L.Separate X) (hr : 0 ≤ R)
    (hi : inside T z.l z.u i) :
    L.Test X i (level a g) ↔ L.query ∧ z.survey.ask T z.l z.u i := by
  rcases h with ⟨hh,hq⟩|⟨he,hq⟩
  · exact hq.test hp hs hr hh hi
  have hn : ¬L.Meets X i := by
    rintro ⟨A,hA,hm⟩
    obtain ⟨t,ht,ht'⟩ := overlap T hm
    exact he _ (hi.1.trans ht.1) (ht.2.trans hi.2) A ⟨hA,ht'⟩
  constructor
  · rintro (⟨A,ha,hm,_⟩|⟨_,⟨A,ha,hm,_⟩,_⟩) <;> exact False.elim (hn ⟨A,ha,hm⟩)
  rintro ⟨_,A,ha,_⟩
  rw [hq] at ha
  exact False.elim (notMem_empty _ ha)

def Next (T : Schedule X m) (L : Scene ι) (R : ℚ) (u a : ℕ) (g : ℤ)
    (t : ℕ) (b : Option (Block ι)) : Prop :=
  match b with
  | none => L.Ordinary T R (level a (g+1)) t
  | some z => z.l ≤ t ∧ t ≤ z.u ∧ z.Correct T L R a (g+1) ∧
    (z.u < u → L.Ordinary T R (level a (g+1)) (z.u+1))

def check (T : Schedule X m) (q : Bool) (i : ι) : Option (Block ι) → Bool
  | none => true
  | some b => decide (b.u < T.last i ∨ (q ∧ b.survey.ask T b.l b.u i))

variable {a l u : ℕ} {g : ℤ} {b : Option (Block ι)}

theorem Next.test (h : L.Next T R u a g (T.first i) b)
    (hp : L.Physical X R) (hs : L.query → L.Separate X) (hr : 0 ≤ R)
    (hi : inside T l u i) :
    L.Test X i (level a (g+1)) ↔ check T L.query i b := by
  cases b with
  | none =>
    exact iff_of_true (.inl ((hp.finds T _ _).mpr
      ⟨⟨_,(T.length i).trans_lt (T.ends _)⟩,⟨le_rfl,T.length i⟩,h⟩)) rfl
  | some z =>
    obtain ⟨hl,hu,hq,hn⟩ := h
    rw [check,decide_eq_true_eq]
    by_cases he : z.u < T.last i
    · have h₀ : z.u+1 ≤ T.last i := he
      exact iff_of_true (.inl ((hp.finds T _ _).mpr ⟨⟨_,h₀.trans_lt (T.ends _)⟩,
        ⟨hu.trans (Nat.le_succ _),h₀⟩,hn (he.trans_le hi.2)⟩)) (.inl he)
    rw [or_iff_right he]
    exact hq.answer hp hs hr ⟨hl,le_of_not_gt he⟩

theorem High.not_floor (h : L.High T R l u (level a g)) (hp : L.Physical X R)
    (hi : inside T l u i) (hs : X.height i < level a (g+1)) :
    i ∉ L.F ↔ i ∉ L.visible T (T.first i) (cutoff a g) (level a (g+1)) := by
  refine ⟨fun hn hi' => hn (mem_filter.mp hi').1,fun hn hf => hn ?_⟩
  have hu : level a g ≤ L.u i := by
    obtain ⟨t,ht,he,_⟩ := hp.floor_witness T hf
    exact (h _ (hi.1.trans ht.2.1) (ht.2.2.trans hi.2)).trans_eq he
  exact mem_filter.mpr ⟨hf,⟨le_rfl,T.length i⟩,
    le_of_not_gt (fun hm => hu.not_gt (hidden_old hp hf hm)),by linarith only [hs,hp.thin hf,X.pos i]⟩

structure Entry (ι : Type) where
  higher : Option (Block ι)
  floor : Finset ι
deriving DecidableEq

def Entry.Sound (T : Schedule X m) (L : Scene ι) (R : ℚ) (u a : ℕ) (g : ℤ) (t : ℕ)
    (s : Entry ι) :=
  L.Next T R u a g t s.higher ∧ s.floor = L.visible T t (cutoff a g) (level a (g+1))

variable [DecidableEq ι]

def Entry.allow (T : Schedule X m) (q : Bool) (i : ι) (s : Entry ι) :=
  check T q i s.higher && decide (i ∉ s.floor)

def static (T : Schedule X m) (q : Bool) (W : Survey ι) (l u : ℕ) (i : ι) :=
  decide (¬(q ∧ W.ask T l u i))

theorem Entry.Sound.admit {s : Entry ι} {W : Survey ι} (h : s.Sound T L R u a g (T.first i))
    (hw : W.Sound T L R l u a g) (hp : L.Physical X R) (hs : L.query → L.Separate X)
    (hr : 0 ≤ R) (hc : 2*R < X.capacity)
    (high : L.High T R l u (level a g)) (hi : inside T l u i)
    (ht : X.height i ≤ R) (hs' : X.height i < level a (g+1)) :
    (i ∉ L.H ∧ i ∉ L.F ∧ L.Group X a g i) ↔
      static T L.query W l u i ∧ s.allow T L.query i := by
  have hn : i ∉ L.H := by
    intro hi'
    have h₀ := (hp.tall i hi').2.2
    unfold r at h₀
    linarith only [h₀,ht,hc]
  rw [Group,h.1.test hp hs hr hi,hw.test hp hs hr high hi,high.not_floor hp hi hs',
    static,allow,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,h.2]
  tauto

end Scene
end SAP.Quantitative.Saturation
