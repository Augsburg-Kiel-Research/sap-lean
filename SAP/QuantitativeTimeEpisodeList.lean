/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeEpisodes

@[expose] public section

/-! Enumerating channel choices from endpoints, cut times, first edges and extremal labels. -/
namespace SAP.Runtime
open Finset

open Quantitative Quantitative.Trim Quantitative.Trim.Time
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R B : Type} [Code R] [Code B]
    {e : Ω → R} {D : Ω → Source} {P : ∀ x, Tape (Tile (D x).Label)}
    {s : ∀ x, Finset (D x).Label} {a b : ∀ x, Option (Tile (D x).Label)}
    {i j : ∀ x, Tile (D x).Label} {t : ∀ x, Time.State (D x).Label}
    {l r : Ω → ℚ} {w : ∀ x, List (Tile (D x).Label)}
    {v : ∀ x, List (List (Tile (D x).Label))}
variable {C : ∀ x, Channel (D x).Label} {A : ∀ x, Trim.Scene (D x).Label}
    {d : Ω → Zone} {p q : Ω → ℚ}
variable {m n : ∀ x, Trim.Scene.Mark (D x).Label}
    {y z : ∀ x, Trim.Scene.Route (D x).Label}

theorem firstEdges (hd : HasInput e D) (hs : Jobs e D s) :
    Scan e (fun x => Trim.Scene.firstEdges (D x).X (s x)) (fun x => tip (D x)) :=
  Scan.cons (Scan.mapTo (timeEdges hd hs) _ _ (Runs.item _ _ _).single) (.const [])

set_option maxHeartbeats 600000 in
theorem episodes (hd : HasInput e D) (hs : Jobs e D s) :
    Scan e (fun x => Trim.Scene.guesses (D x).X (s x)) (fun x => episode (D x)) := by
  let zones := [Zone.left,Zone.middleUp,Zone.middleDown,Zone.right]
  have hz : Scan e (fun _ => zones) (fun _ => zoneCode) := Runs.const (zones.map zoneCode)
  have ht := timeStates hd hs
  have hb : Runs e (fun x => Tile.boundaries (D x).X) := (ends hd).sorted
  have hf := firstEdges hd hs
  have hj : HasJobs e D (fun x => Trim.Scene.ids (ι := (D x).Label)) := (allJobs hd).sorted
  have hp := timePoints hd
  unfold Trim.Scene.guesses
  apply Scan.bind ht
  apply Scan.bind ht.capture
  apply Scan.bind hb.records.capture.capture
  apply Scan.bind hf.capture.capture.capture
  apply Scan.bind hf.capture.capture.capture.capture
  apply Scan.bind hj.capture.capture.capture.capture.capture
  apply Scan.bind hj.capture.capture.capture.capture.capture.capture
  apply Scan.bind hp.records.capture.capture.capture.capture.capture.capture.capture
  apply Scan.bind hp.records.capture.capture.capture.capture.capture.capture.capture.capture
  apply Scan.mapTo hz.capture.capture.capture.capture.capture.capture.capture.capture.capture
  exact (Runs.input _).fst.fst.fst.fst.fst.fst.fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.fst.fst.fst.fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.fst.fst.fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.fst.fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.fst.snd.pair
    ((Runs.input _).fst.fst.snd.pair
    ((Runs.input _).fst.snd.pair
    ((Runs.input _).snd)))))))))

end Low

end SAP.Runtime
