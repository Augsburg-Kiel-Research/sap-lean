/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerContainment

@[expose] public section

/-! # Verified bounds for the integrand arguments -/

namespace SAP.Lower.Box

def rMax := full (ofRat 26 100)
def vMax := full (ofRat 84 100)
def den (r : Box) := (ofNat 1-r)*(ofNat 1-ofNat 2*r)
def adjust (r : Box) := r/(ofNat 1-ofNat 2*r)

theorem one : (ofNat 1).Holds 1 := by simpa using nat_holds 1
theorem two : (ofNat 2).Holds 2 := by simpa using nat_holds 2

theorem r_bounds : (ofNat 2*rMax).hi ≤ (ofNat 1).lo ∧
    (rMax*rMax).hi ≤ (ofNat 1).lo ∧ rMax.hi ≤ (ofNat 1).lo ∧
    0 < (ofNat 1-rMax).lo ∧ 0 < (ofNat 1-ofNat 2*rMax).lo ∧ 0 < (den rMax).lo ∧
    (vMax*vMax/(ofNat 1-rMax)).hi ≤ scale ∧
    0 < (ofNat 2*piBox*sqrt (ofNat 1-rMax*rMax)).lo := by decide +kernel

noncomputable section
def D (P v r : ℝ) := Real.exp (-(v*v/(1-r))) / (2*P*√(1-r*r))
def B (v r : ℝ) := v*√((1+r)/((1-r)*(1-2*r)))
def R (r : ℝ) := r/(1-2*r)

variable {v r r' : Box} {x y P : ℝ}

theorem radius (hr : r.Holds y) (hu : r.Within rMax) :
    (ofNat 1-r).Holds (1-y) ∧ (ofNat 1-ofNat 2*r).Holds (1-2*y) ∧
    (ofNat 1-r*r).Holds (1-y*y) := by
  obtain ⟨ha,hb,hc,_⟩ := r_bounds
  exact ⟨one.sub hr (hr.upper one (hu.2.trans hc)),
    one.sub (two.mul hr) ((two.mul hr).upper one (((Within.self _).mul hu).2.trans ha)),
    one.sub (hr.mul hr) ((hr.mul hr).upper one ((hu.mul hu).2.trans hb))⟩

theorem density_holds (hπ : piBox.Holds P) (hv : v.Holds x) (hr : r.Holds y)
    (hu : r.Within rMax) (hb : v.Within vMax) :
    (density v r).Holds (D P x y) := by
  obtain ⟨_,_,_,hp,_,_,ha,hb'⟩ := r_bounds
  obtain ⟨hx,_,hy⟩ := radius hr hu
  have he := (Within.self (ofNat 1)).sub hu
  have hm := (hv.mul hv).div hx (he.pos hp)
  have hl := ((hb.mul hb).div he hp ((he.pos hp).trans_le hx.ordered)).2.trans ha
  exact (expNeg_holds hm hl).div ((two.mul hπ).mul hy.sqrt)
    (((Within.self _).mul (((Within.self _).sub (hu.mul hu)).sqrt)).pos hb')

theorem denominator_within (h : r.Within r') : (den r).Within (den r') :=
  ((Within.self _).sub h).mul ((Within.self _).sub ((Within.self _).mul h))

theorem argument_holds (hv : v.Holds x) (hr : r.Holds y) (hu : r.Within rMax) :
    (argument v r).Holds (B x y) := by
  obtain ⟨hx,hy,_⟩ := radius hr hu
  exact hv.mul (((one.add hr).div (hx.mul hy)
    ((denominator_within hu).pos r_bounds.2.2.2.2.2.1)).sqrt)

theorem adjust_holds (hr : r.Holds y) (hu : r.Within rMax) :
    (adjust r).Holds (R y) :=
  hr.div (radius hr hu).2.1 (((Within.self _).sub ((Within.self _).mul hu)).pos
    r_bounds.2.2.2.2.1)

theorem argument_within (v : Box) (hr : r.Holds y)
    (h : r.Within r') (hu : r'.Within rMax) :
    (argument v r).Within (argument v r') := by
  obtain ⟨hx,hy,_⟩ := radius hr (h.trans hu)
  have hp := (denominator_within hu).pos r_bounds.2.2.2.2.2.1
  have hd := denominator_within h
  exact (Within.self _).mul ((((Within.self _).add h).div hd hp
    ((hd.pos hp).trans_le (hx.mul hy).ordered)).sqrt)

theorem adjust_within (hr : r.Holds y) (h : r.Within r') (hu : r'.Within rMax) :
    (adjust r).Within (adjust r') := by
  have hp := ((Within.self _).sub ((Within.self _).mul hu)).pos r_bounds.2.2.2.2.1
  have hd := (Within.self (ofNat 1)).sub ((Within.self (ofNat 2)).mul h)
  exact h.div hd hp ((hd.pos hp).trans_le (radius hr (h.trans hu)).2.1.ordered)

end
end SAP.Lower.Box
