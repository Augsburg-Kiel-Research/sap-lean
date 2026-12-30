/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeOneCell

@[expose] public section

/-!
# Computing the addresses of selected tasks

Use the order of the schedule to build an explicit list for each cell.
This avoids any choice of enumeration when producing addresses.
-/
namespace SAP.Cells.Fixed.Config
open Finset DSA.Box

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {I : Instance ι} {m k : ℕ} (C : Config I m k)

def group (c : Fin k) := C.T.ids.filter (fun i => decide (assigns C.witness i = some c))

def positions (lo : Fin k → ℚ) :=
  addresses I C.η lo C.width C.group (assigns C.witness)

theorem mem_group {i : ι} {c : Fin k} :
    i ∈ C.group c ↔ assigns C.witness i = some c := by
  simp [group,C.T.all]

theorem group_nodup (c : Fin k) : (C.group c).Nodup := C.T.nodup.filter _

theorem group_load (c : Fin k) (t : ℚ) :
    amount I.toInstance (C.group c) t ≤ budget C.η (C.width c) := by
  have he : (C.group c).toFinset = (members (assigns C.witness) c).toFinset := by
    ext i
    simp [C.mem_group]
  have hn : (members (assigns C.witness) c).Nodup := nodup_toList _
  rw [amount,← List.sum_toFinset _ (C.group_nodup c),he,
    List.sum_toFinset _ hn]
  change amount I.toInstance (members (assigns C.witness) c) t ≤ _
  rw [members_load]
  exact all_slots I C.width (assigns C.witness) C.positive C.upper C.n_pos
    (fun j => (C.true_test C.witness_ok.1.1 j).le.trans (C.witness_ok.2 j)) c t

theorem ready (lo : Fin k → ℚ)
    (hlo : ∀ c, 0 ≤ lo c) (htop : ∀ c, lo c + C.width c ≤ I.capacity)
    (hsep : ∀ c d, c ≠ d → lo c + C.width c ≤ lo d ∨ lo d + C.width d ≤ lo c) :
    Ready I C.η lo C.width C.group (assigns C.witness) :=
  ⟨C.positive,hlo,htop,hsep,C.group_nodup,fun _ _ => C.mem_group,
    fun _ _ h => (C.allowed_pair (C.mem_group.mp h)).2.2,C.group_load⟩

end SAP.Cells.Fixed.Config

namespace SAP.Quantitative.Rows.Bands
open Cells Cells.Fixed

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {X : Instance ι} {m : ℕ} (T : Schedule X m)

def config (rows a : Answer ι) (n : ℤ) :=
  (setup T (fun _ => size n) (permit X rows a n) (fun _ => size_pos n)
    ε (by norm_num [ε]) (by norm_num [ε])).best

def within (rows a : Answer ι) (n : ℤ) :=
  (config T rows a n).positions (fun _ => lo X n)

theorem within_spec (rows a : Answer ι) {n : ℤ} (hn : n ∈ levels X rows) :
    X.Fits (chosen T rows a n) (fun i => (within T rows a n i:ℝ)) ∧
    ∀ i ∈ chosen T rows a n, Eligible X rows a n i ∧
      lo X n ≤ within T rows a n i ∧
        within T rows a n i + X.height i ≤ lo X n + size n := by
  let C := config T rows a n
  let D := setup T (fun _ => size n) (permit X rows a n) (fun _ => size_pos n)
    ε (by norm_num [ε]) (by norm_num [ε])
  have hw : C.width = fun _ => size n := D.best_parameters.1
  have hp : C.permit = permit X rows a n := D.best_parameters.2.1
  have hr := C.ready (fun _ => lo X n) (fun _ => floor X rows hn)
    (by rw [hw]; exact fun _ => ceiling X n)
    (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
  refine ⟨hr.fits C.accuracy C.upper (fun i hi => (assigned_iff _ _).mp hi),?_⟩
  intro i hi
  obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
  have he := (C.allowed_pair hc).1
  rw [hp] at he
  have hh := hr.in_cell C.accuracy C.upper (C.mem_group.mpr hc)
  change lo X n ≤ within T rows a n i ∧
    within T rows a n i + X.height i ≤ lo X n + C.width c at hh
  rw [hw] at hh
  exact ⟨of_decide_eq_true he,hh⟩

end SAP.Quantitative.Rows.Bands
