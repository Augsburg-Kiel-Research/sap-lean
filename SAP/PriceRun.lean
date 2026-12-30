/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.PriceReady
public import SAP.CellsTinyRows

@[expose] public section

/-! A table per price window, starting from the largest scale.
The algorithm knows only the rational scale list and the release schedule. -/
namespace SAP.Quantitative.Price.Layer
open Cells Finset
open Tiny.Layer (Table cache read credit clean)
variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (V : Plan) (R : ℚ) (r : ℕ) (ks : List ℤ)

structure Series : Prop where
  sorted : ks.Pairwise (· < ·)
  phase : ∀ i ∈ ks, V.phase i = r
  fits : ∀ i ∈ ks, 4*K*V.scale i ≤ R

variable {V R r ks} {k : ℤ}

theorem Series.tail (h : Series V R r (k::ks)) : Series V R r ks :=
  ⟨(List.pairwise_cons.mp h.sorted).2,
    fun j hj => h.phase j (List.mem_cons_of_mem k hj),
    fun j hj => h.fits j (List.mem_cons_of_mem k hj)⟩

theorem Series.apart (h : Series V R r (k::ks)) (j : ℤ) (hj : j ∈ ks) :
    4*K*V.scale k ≤ margin*V.scale j :=
  V.apart ((h.phase k List.mem_cons_self).trans
    (h.phase j (List.mem_cons_of_mem k hj)).symm) ((List.pairwise_cons.mp h.sorted).1 j hj)

theorem Series.allowed (h : Series V R r (k::ks)) (hc : 2*R ≤ X.capacity) :
    2*(4*K*V.scale k) ≤ X.capacity :=
  (mul_le_mul_of_nonneg_left (h.fits k List.mem_cons_self) (by norm_num : (0:ℚ) ≤ 2)).trans hc

variable [DecidableEq ι] [Fintype ι] (V : Plan) (ρ : ℚ) (t : ℕ) (base : Table ι)

def build : List ℤ → Table ι
  | [] => cache m base
  | k::ks =>
    let H := build ks
    if h : 2*(4*K*V.scale k) ≤ X.capacity then
      cache m (step T ρ (V.scale k) t (V.positive k) h H)
    else H

def Sound (R : ℚ) (b : Table ι) := ∀ l u, l ≤ u → u ≤ m → Stored T R l u (b l u)

variable {T V ρ t base}
theorem sound (h : Series V R r ks) (hc : 2*R ≤ X.capacity) (hb : Sound T R base)
    {w : ℚ} (hw : w ≤ R) (hw' : ∀ k ∈ ks, w ≤ margin*V.scale k) :
    Sound T w (build T V ρ t base ks) := by
  induction ks generalizing w with
  | nil =>
    intro l u hl hu
    rw [build,read _ hl hu]
    have b := hb l u hl hu
    exact ⟨b.valid,b.range,fun i hi => middle_mono hw (b.safe i hi)⟩
  | cons k ks ih =>
    have hh : Higher T (V.scale k) (build T V ρ t base ks) :=
      ih h.tail (h.fits k List.mem_cons_self) h.apart
    intro l u hl hu
    rw [build,dite_eq_left (h.allowed hc),read _ hl hu]
    have b := (entry_spec T ρ (V.scale k) t l u _ (V.positive k) (h.allowed hc) hh hl hu).1
    exact ⟨b.valid,b.range,fun i hi => middle_mono (hw' k List.mem_cons_self) (b.safe i hi)⟩

variable {P : Classes ι} {T : Schedule P.X m} {y : ι → ℝ} {D : ι → Bool} {a : Bool}
    {U : Finset ι} {w : ι → ℚ}

theorem covers (hy : P.X.Fits P.s y) (hd : Position.Sides P y D)
    (hs : P.τ = Cutoff.σ) (hr : 2*P.r < P.X.capacity)
    (hu : U ⊆ (graph P y D V.δ).left a) (ht : t ∈ range trials)
    (hw : ∀ i, w i ≠ 0 → ∀ j ∈ marks P V y a U r, ¬P.X.Meet i j)
    (h : Series V R r ks) (hc : 2*R ≤ P.X.capacity) (hb : Sound T R base)
    (hc' : ∀ l u, l ≤ u → u ≤ m → clean P T l → clean P T u →
      credit T w l u ≤ P.X.value (base l u).tasks) :
    (invoice P V y D a U r t w).Covers T ks (clean P T) (build T V P.r t base ks) := by
  obtain ⟨z,hz⟩ := divides hy hu r
  induction ks with
  | nil =>
    intro l u hl hu h₁ h₂
    rw [build,read _ hl hu]
    have e : (invoice P V y D a U r t w).target [] P.X = w := by
      funext i
      simp [Invoice.target,Invoice.fromTall,Invoice.fromSmall,Tiny.Layer.cash,invoice]
    rw [e]
    exact hc' l u hl hu h₁ h₂
  | cons k ks ih =>
    have hh : Higher T (V.scale k) (build T V P.r t base ks) :=
      sound h.tail hc hb (h.fits k List.mem_cons_self) h.apart
    intro l u hl hu' h₁ h₂
    rw [build,dite_eq_left (h.allowed hc),read _ hl hu']
    exact (ready T hy hd hs hr hu ht hz hw (List.pairwise_cons.mp h.sorted).1).propagate
      (V.positive k) (h.allowed hc) hh (ih h.tail) l u hl hu' h₁ h₂

end SAP.Quantitative.Price.Layer
