/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPositionEnclose

@[expose] public section

/-! Round every tall rectangle once. This choice serves both sides at
every slot without knowing which group will use a particular cell. -/
namespace SAP.Position
open Finset
open Tiny (clearance inward inward_fits)
open Quantitative.Cutoff (e η n σ shortCutoff)

abbrev Choice := Fin (2*grid.n+1)
variable {ι : Type} (P : Classes ι) (z : ι → Choice)

def roomOn (a : Bool) (j : ι) :=
  if a then P.residual j - grid.split (P.residual j) (z j)
  else grid.split (P.residual j) (z j)

structure Divided (y : ι → ℝ) : Prop where
  allowed : ∀ j ∈ P.H, grid.offered (P.residual j) (z j)
  floor : ∀ a, ∀ j ∈ P.H, (1-2*(grid.γ:ℝ))*clearance P.X y a j ≤ roomOn P z a j

def FitsPath (i : ι) (p : Place) : Prop :=
  inRange (P.room i) p.2 ∧ grid.right p.2 ≤ P.r ∧
  ∀ j ∈ P.marks i, grid.right p.2 ≤ roomOn P z p.1 j

variable {P z} {y : ι → ℝ} {i j : ι}

def initial (n : ℕ) : Fin (2*n+1) := ⟨0,Nat.zero_lt_succ _⟩

theorem divide (hy : P.X.Fits P.s y) : ∃ z, Divided P z y := by
  classical
  have h (j : ι) (hj : j ∈ P.H) :
      ∃ c, grid.offered (P.residual j) c ∧
        (1-2*(grid.γ:ℝ))*y j ≤ grid.split (P.residual j) c ∧
        (1-2*(grid.γ:ℝ))*((P.residual j:ℝ)-y j) ≤ (P.residual j:ℝ)-grid.split (P.residual j) c := by
    have hs := (Classes.mem_tall hj).1
    have h₁ : y j ≤ (P.residual j:ℝ) := by
      rw [Classes.residual,Rat.cast_sub]
      linarith [hy.top j hs]
    exact grid.rounded (hy.bottom j hs) h₁
  let z (j : ι) : Choice := if hj : j ∈ P.H then (h j hj).choose else initial grid.n
  have hz (j : ι) (hj : j ∈ P.H) : z j = (h j hj).choose := dite_eq_left hj
  refine ⟨z,fun j hj => by rw [hz j hj]; exact (h j hj).choose_spec.1,?_⟩
  intro a j hj
  cases a
  · simp only [clearance,roomOn,Bool.false_eq_true,ite_false,hz j hj]
    exact (h j hj).choose_spec.2.1
  · simp only [clearance,roomOn,ite_true,hz j hj,Rat.cast_sub]
    have hc := (h j hj).choose_spec.2.2
    rw [← show (P.residual j:ℝ) - y j = (P.X.capacity:ℝ)-y j-P.X.height j by
      rw [Classes.residual,Rat.cast_sub]; ring]
    exact hc

theorem Divided.minimum (hz : Divided P z y) (a : Bool) (hj : j ∈ P.H) :
    grid.γ*P.residual j/2 ≤ roomOn P z a j := by
  cases a
  · exact (hz.allowed j hj).1
  · exact (hz.allowed j hj).2

structure Sides (P : Classes ι) (y : ι → ℝ) (side : ι → Bool) : Prop where
  range : ∀ i ∈ P.near, inward P.X y (side i) i + P.X.height i ≤ P.room i
  access : ∀ i ∈ P.near, ∀ j ∈ P.marks i,
    inward P.X y (side i) i + P.X.height i ≤ clearance P.X y (side i) j

theorem sides (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) :
    ∃ side, Sides P y side := by
  classical
  have hh (i : ι) : ∃ a : Bool, i ∈ P.near →
      inward P.X y a i + P.X.height i ≤ P.room i ∧
        ∀ j ∈ P.marks i, inward P.X y a i + P.X.height i ≤ clearance P.X y a j := by
    by_cases hn : i ∈ P.near
    · rcases Classes.fixed_side hy hr hn with h | h
      · exact ⟨false,fun _ => h⟩
      · refine ⟨true,fun _ => ⟨?_,?_⟩⟩
        · change (P.X.capacity:ℝ)-y i-P.X.height i+P.X.height i ≤ _
          simpa [Classes.upper] using h.1
        · intro j hj
          change (P.X.capacity:ℝ)-y i-P.X.height i+P.X.height i ≤
            (P.X.capacity:ℝ)-y j-P.X.height j
          linarith only [h.2 _ hj]
    · exact ⟨false,fun hi => (hn hi).elim⟩
  choose side hside using hh
  exact ⟨side,fun i hi => (hside i hi).1,fun i hi => (hside i hi).2⟩

variable {side : ι → Bool} (A : Plan)

theorem sub_near (P : Classes ι) : P.near ⊆ P.s :=
  (filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))

theorem place (hy : P.X.Fits P.s y) (ht : P.τ = σ) (hz : Divided P z y)
    (hs : Sides P y side) (hi : i ∈ P.S) :
    ∃ p, Uses A P.X y P.room side i p ∧ FitsPath P z i p := by
  obtain ⟨hn,hh⟩ := mem_filter.mp hi
  rw [ht] at hh
  obtain ⟨hlo,hup⟩ := Classes.room_bounds hy hn
  have hpos := (P.X.pos i).trans_le hlo
  let b := inward P.X y (side i) i
  have hb : 0 ≤ b := (inward_fits hy (side i)).bottom i (sub_near P hn)
  have he : b ≤ P.room i := (le_add_of_nonneg_right (P.X.height_pos i).le).trans (hs.range i hn)
  rcases lt_or_ge b ((grid.γ^2*P.room i/16:ℚ):ℝ) with h|h
  · obtain ⟨c,hc,hj,hb'⟩ := grid.reserve_index hpos hb h
    let a := !A.edge
    have hu : grid.right c ≤ grid.γ*P.room i/2 := by
      rcases hc.access with ha|ha
      · have he' : b ≤ (grid.γ:ℝ)*P.room i/2 := by
          apply h.le.trans
          have ht : grid.γ^2*P.room i/16 ≤ grid.γ*P.room i/2 := by
            linarith only [mul_le_mul_of_nonneg_right grid.small (mul_pos grid.pos hpos).le,
              mul_pos grid.pos hpos]
          exact_mod_cast ht
        apply Rat.cast_le (K := ℝ) |>.mp
        push_cast
        exact ha.trans ((mul_le_of_le_one_left hb
          (by linarith [(Rat.cast_pos (K := ℝ) |>.mpr grid.pos)])).trans he')
      · exact ha
    refine ⟨(a,c),⟨hpos,le_of_not_gt hh,hc,fun h => (h hj).elim,
      fun _ => ⟨by simp [a],hb'⟩⟩,distance _ hpos hc,(hc.below he hpos.le).trans hup,?_⟩
    intro j hj
    exact hu.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (P.minimum hj) grid.pos.le) (by norm_num)).trans
        (hz.minimum a (mem_filter.mp hj).1))
  · obtain ⟨c,hc,hj⟩ := grid.normal_index hpos h he
    refine ⟨(side i,c),⟨hpos,le_of_not_gt hh,hc,fun _ => rfl,fun h => (hj h).elim⟩,
      distance _ hpos hc,(hc.below he hpos.le).trans hup,?_⟩
    intro j hj
    have htall := (mem_filter.mp hj).1
    apply hc.accessible ((le_add_of_nonneg_right (P.X.height_pos i).le).trans
      (hs.access i hn j hj)) _ (hz.floor _ _ htall)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (P.minimum hj) grid.pos.le)
      (by norm_num : (0:ℚ) ≤ 2)).trans (hz.minimum _ htall)

end SAP.Position
