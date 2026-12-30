/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeLeaves
public import SAP.QuantitativeRecovery

@[expose] public section

/-!
# Transport, saturation and loss of the second comparison

The two Hall deficiencies are accounted for separately. The fine flow
controls the location of the retained tasks. Only the coarse flow is
charged for supporting bodies in the pair-slack comparison.
-/
noncomputable section
namespace SAP.Quantitative

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

/-- Additive deficiency at a window length `L` and sample count `N`.
The last term charges the two possible omissions of exceptional names. -/
def deficiency (N L exceptional : ℝ) : ℝ :=
  3/N + (3*b + 6*(b/64) + 3/2^210)*(L/N) + 2*(1+1/N)*exceptional

def fine (exc : ℝ) : ℝ := deficiency (2^86) (2^135) exc

def coarse (exc : ℝ) : ℝ := deficiency (2^103) (2^125) exc

theorem fine_bound {exc : ℝ} (h : exc ≤ (4+6*4004)*b) : fine exc < (9/10)/2^76 := by
  norm_num [fine,deficiency,b] at h ⊢
  linarith only [h]

theorem coarse_bound {exc : ℝ} (h : exc ≤ (4+6*4004)*b) : coarse exc < 1/2^101 := by
  norm_num [coarse,deficiency,b] at h ⊢
  linarith only [h]

/-- Accounting for the positive-flow endpoints after restricting to the
dominant sides. `missH` and `missJ` count only names with no positive flow. -/
structure Flow (q : Mass) (full deficiency : ℝ) where
  split : ℝ
  sent : ℝ
  missH : ℝ
  missJ : ℝ
  twoSides : split ≤ 2*deficiency + 6*b
  dominant : q.H - full - split - 2*deficiency ≤ sent
  tall : sent ≤ q.H - missH
  neighbor : sent ≤ q.J - missJ

theorem Flow.missed {q : Mass} {full d : ℝ} (t : Flow q full d)
    (h : q.Near) (ha : q.A + full ≤ 2+b) :
    t.missH ≤ 4*d + 12*b ∧ t.missJ ≤ 4*d + 12*b := by
  have hf : full ≤ 3*b := by linarith only [h.a_low,ha]
  have hb : 0 ≤ b := by norm_num [b]
  constructor
  · linarith only [t.twoSides,t.dominant,t.tall,hf,hb]
  · linarith only [t.twoSides,t.dominant,t.neighbor,hf,h.J_bounds.2]

/-- Loss per side after dividing by the coloring probability, with
`D = p²` and `p = 2^(-46)` in this comparison. -/
def saturationCost (H preliminary missH : ℝ) : ℝ :=
  (4/2^43 + 48/2^46 + 12/2^46)*H + (preliminary+20*b)/(1/2^46) + 6*missH

def sideError (H : ℝ) : ℝ := (34/10)/2^40 * H

theorem saturation_cost_bound {H preliminary missH : ℝ} (hh : 1/2^32 < H)
    (ho : preliminary ≤ 1/2^120) (hm : missH ≤ 1/2^74) :
    saturationCost H preliminary missH < sideError H := by
  norm_num [saturationCost,sideError,b] at hh ho hm ⊢
  linarith only [hh,ho,hm]

/-- Profit data on the two sides. After reflection `x` is the larger
explicit side. `left` and `right` are before the pair deletion. `Y`
and `Z` are after it. -/
structure Transport (q : Mass) where
  full : ℝ
  short : ℝ
  away : ℝ
  extra : ℝ
  preliminary : ℝ
  pair : ℝ
  fineFlow : Flow q full (fine (short+away))
  coarseFlow : Flow q full (coarse (short+away))
  x : ℝ
  other : ℝ
  left : ℝ
  right : ℝ
  Y : ℝ
  Z : ℝ
  reflect : other ≤ x
  endpoints : x + other = q.J - fineFlow.missJ
  total : left + right ≤ q.S
  satLeft : x - left ≤ saturationCost q.H preliminary fineFlow.missH
  satRight : other - right ≤ saturationCost q.H preliminary fineFlow.missH
  deleted : left + right - (Y+Z) ≤ pair
  floor : Y ≤ left
  ceiling : Z ≤ right

namespace Transport
variable {q : Mass} (t : Transport q)

/-- These are lower bounds on the scores from the mixed, position, outer
and joint comparisons. The bound for the mixed comparison charges at most
`6b` for the two-row deletion and `9b` at each edge. -/
def mixedScore : ℝ := q.H + q.M + q.S - 25*b

def fullScore : ℝ := q.A + t.full

def shortScore : ℝ := q.B + t.short - 18*(b/1024)

def awayScore : ℝ := q.B + t.away/(2*4004)

def extraScore : ℝ := q.B + t.extra/2

def outerScore : ℝ := q.C - t.short - t.extra + t.preliminary/8

def jointScore : ℝ := q.C - t.coarseFlow.missJ + t.pair/2^6

def base : ℝ := q.B - (q.S - (t.Y+t.Z)) - t.fineFlow.missH - 6*b

structure Scores (t : Transport q) (covers : ℝ → Prop) : Prop where
  mixed : covers (mixedScore (q := q))
  full : covers t.fullScore
  short : covers t.shortScore
  away : covers t.awayScore
  extra : covers t.extraScore
  outer : covers t.outerScore
  joint : covers t.jointScore

variable {t} {covers : ℝ → Prop}

theorem Scores.map {covers' : ℝ → Prop} (ht : t.Scores covers)
    (h : ∀ a, covers a → covers' a) : t.Scores covers' :=
  ⟨h _ ht.mixed,h _ ht.full,h _ ht.short,h _ ht.away,h _ ht.extra,h _ ht.outer,h _ ht.joint⟩

abbrev Low (t : Transport q) := t.Scores (fun a => a ≤ 2+b)

theorem Low.small (ht : t.Low) (h : q.Near) : q.S ≤ q.H + 100*b := by
  have hm : q.H + q.M + q.S - 25*b ≤ 2+b := ht.mixed
  have hc := h.c_low
  unfold Mass.C at hc
  have hb : 0 ≤ b := by norm_num [b]
  linarith only [hm,hc,h.J_bounds.2,hb]

theorem Low.short_bound (ht : t.Low) (h : q.Near) : t.short ≤ 4*b := by
  have hs : q.B + t.short - 18*(b/1024) ≤ 2+b := ht.short
  have hb : 0 ≤ b := by norm_num [b]
  linarith only [hs,h.b_low,hb]

theorem Low.exceptional (ht : t.Low) (h : q.Near) :
    t.short + t.away ≤ (4+6*4004)*b := by
  have ha : q.B + t.away/(2*4004) ≤ 2+b := ht.away
  linarith only [ht.short_bound h,ha,h.b_low]

theorem Low.preliminary (ht : t.Low) (h : q.Near) : t.preliminary ≤ 1/2^120 := by
  have he : q.B + t.extra/2 ≤ 2+b := ht.extra
  have ho : q.C - t.short - t.extra + t.preliminary/8 ≤ 2+b := ht.outer
  have ht' : t.preliminary ≤ 8*13*b := by
    linarith only [he,ho,ht.short_bound h,h.b_low,h.c_low]
  exact ht'.trans (by norm_num [b])

theorem Low.fine_missed (ht : t.Low) (h : q.Near) :
    t.fineFlow.missH ≤ 1/2^74 ∧ t.fineFlow.missJ ≤ 1/2^74 := by
  have hf := fine_bound (ht.exceptional h)
  have he : 4*fine (t.short+t.away)+12*b ≤ 1/2^74 := by
    norm_num [b] at hf ⊢
    linarith only [hf]
  obtain ⟨hh,hj⟩ := t.fineFlow.missed h ht.full
  exact ⟨hh.trans he,hj.trans he⟩

theorem Low.coarse_missed (ht : t.Low) (h : q.Near) :
    t.coarseFlow.missJ ≤ 1/2^97 := by
  have hc := coarse_bound (ht.exceptional h)
  apply (t.coarseFlow.missed h ht.full).2.trans
  norm_num [b] at hc ⊢
  linarith only [hc]

theorem Low.pair (ht : t.Low) (h : q.Near) : t.pair ≤ 1/2^90 := by
  have hj : q.C - t.coarseFlow.missJ + t.pair/2^6 ≤ 2+b := ht.joint
  have hp : t.pair ≤ 2^6*(1/2^97+3*b) := by
    linarith only [hj,h.c_low,ht.coarse_missed h]
  exact hp.trans (by norm_num [b])

theorem Low.side (ht : t.Low) (h : q.Near) (hh : 1/2^32 < q.H) :
    t.x - t.left ≤ sideError q.H ∧ t.other - t.right ≤ sideError q.H := by
  have hc := saturation_cost_bound hh (ht.preliminary h) (ht.fine_missed h).1
  exact ⟨t.satLeft.trans hc.le,t.satRight.trans hc.le⟩

theorem Low.floor_explicit (ht : t.Low) (h : q.Near) (hh : 1/2^32 < q.H) :
    (49/100)*q.H ≤ t.x := by
  have hm := (ht.fine_missed h).2
  have hj := h.J_bounds.1
  norm_num [b] at hm hj hh ⊢
  linarith only [t.reflect,t.endpoints,hm,hj,hh]

theorem Low.recovered (ht : t.Low) (h : q.Near) (hh : 1/2^32 < q.H) :
    t.x - delta q.H ≤ t.Y ∧ t.Y ≤ t.x + delta q.H ∧ 2 - delta q.H ≤ t.base := by
  obtain ⟨hl,hr⟩ := ht.side h hh
  obtain ⟨hm,hj⟩ := ht.fine_missed h
  have hs := ht.small h
  have hp := ht.pair h
  have hj' := h.J_bounds.1
  have hb := h.b_low
  norm_num [base,delta,sideError,b] at hh hl hr hm hj hs hp hj' hb ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [hh,hl,hp,t.deleted,t.ceiling]
  · linarith only [hh,hr,hj,hs,hj',t.endpoints,t.total,t.floor]
  · linarith only [hh,hl,hr,hm,hj,hs,hp,hj',hb,t.endpoints,t.deleted]

theorem Low.gain (ht : t.Low) (h : q.Near) (hh : 1/2^32 < q.H)
    (u : Recovery q.H t.x t.Y t.base) : 2+b < u.easy ∨ 2+b < u.owner := by
  obtain ⟨hl,hu,hb⟩ := ht.recovered h hh
  exact u.gain hh (ht.floor_explicit h hh) hl hu hb

end Transport
end SAP.Quantitative
