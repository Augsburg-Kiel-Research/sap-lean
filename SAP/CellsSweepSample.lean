/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepPhysical
public import SAP.CellsSweepListed

@[expose] public section

/-! The saturation sample uses actual explicit records from the polynomial menu and satisfies all path conditions. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny
open scoped Classical
noncomputable section


namespace View
variable {ι : Type} [DecidableEq ι] (Q : View ι)

theorem physical (hr : 2*Q.P.r < Q.X.capacity) : Q.scene.Physical Q.X Q.P.r := by
  refine ⟨Q.feasible hr,by norm_num [scene],?_,?_,?_,?_,?_,?_⟩
  · intro A hA
    have hh : A ∈ Q.H := hA
    refine ⟨Rat.cast_nonneg.mp (v_nonneg hh),Q.v_le _,?_⟩
    rcases Q.v_witness A with h|⟨j,hj,hp,e⟩
    · exact .inl h
    exact .inr ⟨j,hj,(Q.agrees _ _).mpr hp,e⟩
  · intro j hj
    have hh : j ∈ Q.F := hj
    obtain ⟨A,hA,hp,e⟩ := u_witness hh
    exact ⟨Rat.cast_nonneg.mp ((ranges hh).1.trans (ranges hh).2.1),
      A,hA,(Q.agrees _ _).mpr hp,e⟩
  · intro A hA j hj hp
    have hp' := (Q.agrees _ _).mp hp
    exact ⟨v_at hj hp',pair_slack hA hj hp'⟩
  · intro A hA
    have hh : A ∈ Q.H := hA
    have hl := room_lower hh
    have hb := (band_bounds hh).1
    have hv := Rat.cast_le (K := ℝ) |>.mpr (Q.v_le A)
    have hu := cover_lower hh
    change Q.v A/2^154 ≤ Q.room A ∧ Q.v A/2^154 ≤ Q.r A - Q.room A
    rw [room,sub_sub_cancel]
    unfold δ at hl hu
    unfold small at hb
    constructor <;> apply Rat.cast_le (K := ℝ) |>.mp
    · rw [← show Q.room A = Q.r A - Q.cover A from rfl]
      push_cast
      linarith only [hl,hb,hv,(propsH hh).2.2.1]
    push_cast
    linarith only [hu]
  · intro A hA
    obtain ⟨hl,hu⟩ := band_bounds (Q := Q) hA
    refine ⟨?_,hu⟩
    apply Rat.cast_le (K := ℝ) |>.mp
    change ((Q.r A / 2^96:ℚ):ℝ) ≤ Q.band A
    unfold small at hl
    push_cast
    linarith only [hl]
  intro j hj
  obtain ⟨hl,hu,_⟩ := bottom_bounds (Q := Q) hj
  refine ⟨?_,hu,?_⟩
  · apply Rat.cast_le (K := ℝ) |>.mp
    change ((Q.u j / 2^154:ℚ):ℝ) ≤ Q.bottom j
    unfold δ at hl
    push_cast
    linarith only [hl]
  apply Rat.cast_le (K := ℝ) |>.mp
  rw [Q.edge_eq,Rat.cast_mul,Rat.cast_ofNat]
  exact Q.edge_le _

end View
open Cutoff (radius Retained classes full)
variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Instance ι} {k : ℕ} {s : Finset ι}
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids) {y : ι → ℝ} {D : ι → Bool}

theorem menuSide (h : Retained X k s) (hy : X.Fits s y) (hd : Position.Sides (classes X k s) y D)
    (hp : 0 < X.value s) (a : Bool)
    (low : ∀ (L : Scene ι), L.Listed (Scene.menu X (radius X k)) → L.Physical X (radius X k) →
      ∀ t, Covers X s (L.trials X k ids hn all) t → t ≤ 2+2*b) :
    let P := classes X k s
    (P.mass hp).Near → 1/2^32 < (P.mass hp).H → full P ≤ 3*b →
      (P.mass hp).S ≤ (P.mass hp).H + 100*b →
      wt P (prelim P y D) ≤ 1/2^120 → wt P (remain P y D) ≤ 1/2^74 →
      wt P (J P y D a) - wt P (T P y D a) < sideError (P.mass hp).H := by
  intro P hm hh hf hs ho hr
  apply side (w := widths P y a) hp hm hh hf hs ho hr
  intro c
  let Q : View ι := ⟨P,y,D,a,c,hy,hd⟩
  exact low Q.scene (Q.listed _) (Q.physical (Cutoff.radius_small X k)) Q.expected
    (Q.trials_cover rfl rfl h ids hn all hp)

end
end SAP.Quantitative.Saturation
