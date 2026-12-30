/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFrameBits
public import SAP.QuantitativeTimeRestore

@[expose] public section

/-! Polynomial-time common-cut local ratio, including the tile search using this routine. -/
namespace SAP.Runtime
open Finset

open Quantitative
namespace Low
variable {Ω : Type 1} {R : Type} [Code R] {e : Ω → R} {D : Ω → Source}

open LocalRatio Windows
attribute [local instance 2100] Finset.decidableDforallFinset

set_option synthInstance.maxSize 512
open SAP.Runtime.Low.Frame
variable {q : ∀ x, Frame (D x)}
variable {i j : ∀ x, Choice (D x)} {s : ∀ x, Finset (Choice (D x))}
open Turing.MultiTapeTM

theorem Choices.after (h : Choices e D s) (hd : HasInput e D) :
    HasFrame e D (fun x => Frame.after (s x) (s x).card) := by
  let t := fun x n => (Frame.after (s x) n).record
  let c := iterInput e (fun x => (s x).card) t
  have hp : Runs e (fun x => profits (D x)) :=
    Scan.map hd.ids (fun x => (D x).X.profit) HasJobs.item.profit
  have hg : Bound e (fun x => Policy.digits (profits (D x))) :=
    hp.size.mul (hp.count.bound.add (.const 1))
  have hi : HasFrame c (fun u => D u.w) (fun u => Frame.after (s u.w) u.i) := Runs.prev
  exact (HasSet.card h).iter t h.start hi.step
    (budget_bound (HasSet.card h).bound h.size hg)
    (fun x n hn => costs (after_good (s x) n) hn)

theorem Choices.solve (h : Choices e D s) (hd : HasInput e D) :
    HasAnswer e D (fun x => LocalRatio.solve (D x).X task (bottom (D x).X) (s x)) := by
  apply Choices.output _ hd
  apply (restore_list (D := D) (l := fun x => (Frame.after (s x) (s x).card).saved)
    (h.after hd).snd).congr
  intro x
  exact congrArg (pack _) (selected_eq (s x)).symm

theorem Jobs.windows {t : ∀ x, Finset (D x).Label} {f g : ∀ x, (D x).Label → ℚ}
    (h : Jobs e D t) (hd : HasInput e D) (hf : HasTab e D f) (hg : HasTab e D g) :
    HasAnswer e D (fun x => Windows.solve (D x).X (f x) (g x) (t x)) :=
  (h.candidates hf hg).solve hd

theorem Jobs.cut {t : ∀ x, Finset (D x).Label} (h : Jobs e D t)
    (hd : HasInput e D) (k : ℕ) :
    HasAnswer e D (fun x => Tile.cut (D x).X (t x) k) := by
  apply tile_run hd (2*k) (fun x => Tile.cutStep (D x).X (t x))
  intro Γ A _ p z hz l r a hl hr ha
  have hv : HasInput z (fun y => D (p y)) := hd.base hz
  have ht : Jobs z (fun y => D (p y)) (fun y => t (p y)) := h.base hz
  exact join hv ha ((ht.inner hl hr).windows hv (lower_tab hv ha) (upper_tab hv ha))

end Low

end SAP.Runtime
