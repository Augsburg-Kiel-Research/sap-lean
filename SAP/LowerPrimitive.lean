/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerQuantile

@[expose] public section

/-! # Constructing primitives by a supremum of lower sums

On a compact interval take the supremum of increments of functions whose
secants never exceed any upper bound for the integrand on the same interval.
Concatenation of these functions gives additivity. The two constant
envelopes on arbitrarily short intervals then identify the derivative.
-/

namespace SAP.Lower.Primitive
open Set
noncomputable section

def Allowed (f : ℝ → ℝ) (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → ∀ u, (∀ t ∈ Icc x y, f t ≤ u) →
    g y - g x ≤ u*(y-x)

def increments (f : ℝ → ℝ) (a b : ℝ) :=
  {z : ℝ | ∃ g, Allowed f a b g ∧ z = g b - g a}

def area (f : ℝ → ℝ) (a b : ℝ) := sSup (increments f a b)

variable {f g : ℝ → ℝ} {a b c : ℝ}

theorem lower_mem (m : ℝ) (hm : ∀ t ∈ Icc a b, m ≤ f t) :
    m*(b-a) ∈ increments f a b := by
  refine ⟨fun x => m*x,?_,by ring⟩
  intro x y hx hy hz u hu
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_right
    ((hm x ⟨hx,hy.trans hz⟩).trans (hu x ⟨le_rfl,hy⟩)) (sub_nonneg.mpr hy)

theorem nonempty (hf : Continuous f) (a b : ℝ) : (increments f a b).Nonempty := by
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := a) (b := b)).bddBelow_image hf.continuousOn
  exact ⟨_,lower_mem m (fun t ht => hm ⟨t,ht,rfl⟩)⟩

theorem upper (h : a ≤ b) (M : ℝ) (hM : ∀ t ∈ Icc a b, f t ≤ M) :
    M*(b-a) ∈ upperBounds (increments f a b) := by
  rintro _ ⟨g,hg,rfl⟩
  exact hg a b le_rfl h le_rfl M hM

theorem bounded (hf : Continuous f) (h : a ≤ b) : BddAbove (increments f a b) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hf.continuousOn
  exact ⟨_,upper h M (fun t ht => hM ⟨t,ht,rfl⟩)⟩

theorem concat (h : a ≤ b) (h' : b ≤ c) {u v : ℝ}
    (hu : u ∈ increments f a b) (hv : v ∈ increments f b c) :
    u+v ∈ increments f a c := by
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  let g := fun t => if t ≤ b then p t else p b + (q t-q b)
  have hl : ∀ t, t ≤ b → g t = p t := fun t ht => by simp [g,ht]
  have hr : ∀ t, b ≤ t → g t = p b+(q t-q b) := by
    intro t ht
    rcases ht.eq_or_lt with he|he
    · simp [←he,g]
    · simp [g,not_le.mpr he]
  refine ⟨g,?_,by rw [hl a h,hr c h'];ring⟩
  intro x y hx hy hz M hM
  rcases le_total y b with he|he
  · rw [hl x (hy.trans he),hl y he]
    exact hp x y hx hy he M hM
  rw [hr y he]
  rcases le_total x b with hxb|hxb
  · rw [hl x hxb]
    have hp' := hp x b hx hxb le_rfl M
      (fun t ht => hM t ⟨ht.1,ht.2.trans he⟩)
    have hq' := hq b y le_rfl he hz M
      (fun t ht => hM t ⟨hxb.trans ht.1,ht.2⟩)
    linarith
  rw [hr x hxb]
  linarith [hq x y hxb hy hz M hM]

theorem area_add (hf : Continuous f) (h : a ≤ b) (h' : b ≤ c) :
    area f a c = area f a b + area f b c := by
  apply le_antisymm
  · apply csSup_le (nonempty hf _ _)
    rintro z ⟨g,hg,rfl⟩
    have hl : g b-g a ≤ area f a b := le_csSup (bounded hf h)
      ⟨g,fun x y hx hy hz => hg x y hx hy (hz.trans h'),rfl⟩
    have hr : g c-g b ≤ area f b c := le_csSup (bounded hf h')
      ⟨g,fun x y hx hy hz => hg x y (h.trans hx) hy hz,rfl⟩
    linarith
  · apply le_sub_iff_add_le.mp
    refine csSup_le (nonempty hf _ _) fun u hu => ?_
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    apply le_sub_iff_add_le.mp
    refine csSup_le (nonempty hf _ _) fun v hv => ?_
    apply le_sub_iff_add_le.mpr
    rw [add_comm]
    exact le_csSup (bounded hf (h.trans h')) (concat h h' hu hv)

def integral (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then area f 0 t else -area f t 0

theorem difference (hf : Continuous f) (h : a ≤ b) :
    integral f b - integral f a = area f a b := by
  unfold integral
  by_cases ha : 0 ≤ a
  · simp only [ha,ha.trans h,ite_true]
    linarith [area_add hf ha h]
  rw [ite_eq_right ha]
  split
  · rename_i hb; linarith [area_add hf (le_of_not_ge ha) hb]
  · rename_i hb; linarith [area_add hf h (le_of_not_ge hb)]

theorem zero (hf : Continuous f) : integral f 0 = 0 := by
  have he := difference hf (le_refl (0:ℝ))
  simpa [integral] using he.symm

end
end SAP.Lower.Primitive
