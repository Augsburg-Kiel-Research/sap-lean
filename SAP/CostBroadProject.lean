/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBroadData

@[expose] public section

/-! Clamp the survey to the current slab. The operation retains names, routes and the original size bound. -/
namespace SAP.Runtime.Low
open Quantitative Quantitative.Trim Quantitative.Trim.Broad Finset
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {Ω Γ : Type 1} {R A S W : Type} [Code R] [Code A] [Code S] [Code W]
    {e : Ω → R} {P : Ω → Book S W}
    {a b c d : ∀ x, (P x).σ} {l r : Ω → ℚ} {G : Ω → Broad.Grid}
    {Q : Ω → Broad.Cell} {j i : ∀ x, (P x).D.Label}
    {v : Ω → ℚ} {k : Ω → ℕ} {n : Ω → ℤ}
    {u w : ∀ x, (P x).Bundle}
    {f g z : ∀ x, (P x).Item}
    {F : ∀ x, (P x).Pages} {p q t : ∀ x, (P x).Batch}

def Book.clamp (B : Book S W) (roof l r : ℚ) (b : B.σ) : Book S W where
  D := B.D
  σ := B.σ
  W := B.W
  survey := Broad.project B.survey l r
  test := Broad.check B.test roof l r b
  key := B.key
  path := B.path
  limit := B.limit
  bound := fun h => B.bound h

theorem HasBook.clamp (h : HasBook e P) (hv : Runs e v) (hl : Runs e l) (hr : Runs e r)
    (hb : HasMark e P b) :
    HasBook e (fun x => (P x).clamp (v x) (l x) (r x) (b x)) where
  data := h.data
  states := h.states
  limit := h.limit
  getOptions f _ hf _ _ _ _ hs ht ha hc :=
    h.getOptions f hf ((hr.base hf).min ((hl.base hf).max hs))
      ((hr.base hf).min ((hl.base hf).max ht)) ha hc
  getPay f _ hf _ hw := h.getPay f hf hw
  getJoin f _ hf _ _ hu hw := h.getJoin f hf hu hw
  getTest f _ hf _ _ _ hi hz ha := by
    have hh := h.pull f hf
    have hp := hh.test hi hz ha
    have hu := hr.base (p := f) hf
    have he := hh.test hi hu (hb.base (p := f) hf)
    have ht := hu.lt (hv.base (p := f) hf)
    apply (((hl.base (p := f) hf).le hz).and
      ((hz.le hu).and (hp.and (ht.negBool.or he.negBool)))).congr
    intro x
    apply Bool.eq_iff_iff.mpr
    simp [Book.clamp,Broad.check,imp_iff_not_or]

end SAP.Runtime.Low
