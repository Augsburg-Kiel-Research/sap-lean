/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimBits
public import SAP.QuantitativeTimeTileMenu
public import SAP.QuantitativeTimeGrid
public import SAP.QuantitativeHistoryCompare

@[expose] public section

/-! # A canonical record for the recent-job history and its coordinate grid -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}


namespace Book
variable (T : Book S W)
abbrev Moment := Trim.Key T.D.Label T.σ
abbrev Diary := History.Rows T.D.Label T.σ T.W

abbrev logbook (grid : List ℚ) (k : ℕ) (roof : ℚ) (b : T.σ) :=
  History.mk T.survey T.D.X T.test grid k roof b

def moment : T.Moment ↪ ℚ × S × List Job where
  toFun p := (p.atY,T.key p.mark,pack T.D.key p.seen)
  inj' := by
    rintro ⟨x,a,s⟩ ⟨y,b,t⟩ h
    simpa only [Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,Key.mk.injEq] using h

def entry (p : T.Moment × T.Piece) := (T.moment p.1,T.piece p.2)
end Book

abbrev HasMoment (e : Ω → R) (P : Ω → Book S W) (m : ∀ x, (P x).Moment) :=
  Runs e (fun x => (P x).moment (m x))

abbrev HasDiary (e : Ω → R) (P : Ω → Book S W) (ys : ∀ x, (P x).Diary) :=
  Scan e ys (fun x => (P x).entry)
variable {k : ℕ} {grid : Ω → List ℚ} {m : ∀ x, (P x).Moment}
    {ys : ∀ x, (P x).Diary} {c : ∀ x, (P x).σ}

theorem HasBook.points (h : HasBook e P) (hv : Rationals e V) :
    Rationals e (fun x => Trim.points (P x).D.X (V x)) := by
  have hh := HasSet.insert ((allJobs h.data).reals (fun x => (P x).D.X.height)
    Jobs.item.height) (i := fun _ => 0) (.const 0)
  refine HasSet.insert (HasSet.image (HasSet.pairs hv (Rationals.meshGrid hh h.data.card))
    _ ?_) (.const 0)
  exact HasSet.item.fst.add HasSet.item.snd

theorem HasBook.moments (h : HasBook e P) (hg : Runs e grid) (k : ℕ)
    (roof : Ω → ℚ) (b : ∀ x, (P x).σ) :
    Scan e (fun x => ((P x).logbook (grid x) k (roof x) (b x)).keys)
      (fun x => (P x).moment) := by
  let d := read grid e (fun _ z => z)
  have hc : HasBook d (fun u => P u.w) := h.capture
  apply hg.records.bind
  apply hc.states.bind
  apply Scan.mapTo (guesses hc.capture.data k)
  exact Runs.slot.capture.capture.pair ((Runs.item _ _ _).capture.pair Sets.item)

theorem HasMoment.atY (h : HasMoment e P m) : Runs e (fun x => (m x).atY) :=
  h.fst

theorem HasMoment.mark (h : HasMoment e P m) : HasMark e P (fun x => (m x).mark) :=
  h.snd.fst

theorem HasMoment.seen (h : HasMoment e P m) :
    Jobs e (fun x => (P x).D) (fun x => (m x).seen) :=
  h.snd.snd

theorem HasDiary.find (h : HasDiary e P ys) (hm : HasMoment e P m) :
    HasDiary e P (fun x => (ys x).filter fun q => decide (q.1 = m x)) := by
  apply Scan.filter h
  exact Runs.embEq (e := read ys e (fun x => (P x).entry)) (fun u => (P u.w).moment)
    (v := fun u => u.item.1) (w := fun u => m u.w) (Runs.item _ _ _).fst hm.capture

end Low
end SAP.Runtime
