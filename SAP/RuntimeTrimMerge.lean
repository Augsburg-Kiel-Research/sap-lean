/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimMatrix
public import SAP.QuantitativeTimeBookAccess
public import SAP.RuntimeSceneTests

@[expose] public section

/-! # Joining optimal subpaths in adjacent bands -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

section
variable {Ω : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R}
    {I : Ω → Type} {s : ∀ x, List (I x)} {a : ∀ x, I x → A}

theorem Scan.maxList (h : Scan e s a) (f : ∀ x, I x → ℚ)
    (k : Runs (read s e a) (fun u => f u.w u.item)) :
    Scan e (fun x => ((s x).argmax (f x)).toList) a := by
  let b := fun x i => ([a x i],f x i)
  have hb : Scan e s b := h.map _ ((Runs.item _ _ _).single.pair k)
  apply ((hb.maxRecord f (Runs.item _ _ _).snd).getD (.const ([],0))).fst.congr
  intro x
  dsimp only [b]
  cases (s x).argmax (f x) <;> rfl

end

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}

variable {xs : ∀ x, List (P x).Piece} {ls : ∀ x, List (P x).Matrix}

theorem HasMatrix.get (h : HasMatrix e P M) (ha : HasMark e P a) (hb : HasMark e P b) :
    HasPieces e P (fun x => Trim.Matrix.get (M x) (a x) (b x)) := by
  let c := read M e (fun x => (P x).cell)
  have hp := Runs.embEq (e := c) (fun u => (P u.w).pair)
    (v := fun u => u.item.1) (w := fun u => (a u.w,b u.w))
    (Runs.item _ _ _).fst (ha.pair hb).capture
  have ht := Scan.filter h (fun x z => decide (z.1 = (a x,b x))) hp
  apply ht.mapTo
  exact (Runs.item _ _ _).snd

omit [Code S] in
theorem HasPieces.item :
    HasPiece (read xs e (fun x => (P x).piece)) (fun u => P u.w) (fun u => u.item) :=
  Runs.item _ _ _

theorem HasBook.argmax (h : HasBook e P) (hs : HasPieces e P xs) :
    HasPieces e P (fun x => ((xs x).argmax ((P x).survey.score (P x).D.X)).toList) := by
  apply Scan.maxList hs
  exact h.capture.score HasPieces.item

theorem HasBook.via (h : HasBook e P) (hm : HasMatrix e P M) (hn : HasMatrix e P N)
    (ha : HasMark e P a) (hb : HasMark e P b) :
    HasPieces e P (fun x => Trim.Matrix.via (P x).survey (M x) (N x) (a x) (b x)) := by
  let c := read (fun x => (P x).survey.states) e (fun x => (P x).key)
  have hc : HasBook c (fun u => P u.w) := h.capture
  have hy : HasMark c (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hx : HasMatrix c (fun u => P u.w) (fun u => M u.w) := hm.capture
  have hz : HasMatrix c (fun u => P u.w) (fun u => N u.w) := hn.capture
  have ht := hx.get ha.capture hy
  have hw := hz.get hy hb.capture
  let d := read (fun u : Cursor (fun x => (P x).survey.states) =>
    Trim.Matrix.get (M u.w) (a u.w) u.item) c (fun u => (P u.w).piece)
  have hd : HasBook d (fun u => P u.w.w) := hc.capture
  have hp : HasPiece d (fun u => P u.w.w) (fun u => u.item) := HasPieces.item
  have hg : HasPieces d (fun u => P u.w.w)
      (fun u => Trim.Matrix.get (N u.w.w) u.w.item (b u.w.w)) := hw.capture
  apply h.states.bind
  apply Scan.bind ht
  apply Scan.mapTo hg
  exact hd.capture.fill hp.capture HasPieces.item

theorem HasBook.merge (h : HasBook e P) (hm : HasMatrix e P M) (hn : HasMatrix e P N) :
    HasMatrix e P (fun x => Trim.Matrix.merge (P x).survey (P x).D.X (M x) (N x)) := by
  have hc : HasBook (pairRead e P) (fun u => P u.w) := h.capture
  apply h.tabulate
  apply hc.argmax
  exact hc.via hm.capture hn.capture (Runs.item _ _ _).fst (Runs.item _ _ _).snd

abbrev HasMatrices (e : Ω → R) (P : Ω → Book S W) (ls : ∀ x, List (P x).Matrix) :=
  Scan e ls (fun x M => M.map (P x).cell)

theorem HasMatrices.flatten (h : HasMatrices e P ls) :
    HasMatrix e P (fun x => (ls x).flatten) :=
  h.join.congr fun _ => by simp [List.map_flatten]

theorem HasBook.best (h : HasBook e P) (hl : HasMatrices e P ls) :
    HasMatrix e P (fun x => Trim.Matrix.best (P x).survey (P x).D.X (ls x)) := by
  have hc : HasBook (pairRead e P) (fun u => P u.w) := h.capture
  apply h.tabulate
  apply hc.argmax
  exact HasMatrix.get hl.flatten.capture (Runs.item _ _ _).fst (Runs.item _ _ _).snd

end Low
end SAP.Runtime
