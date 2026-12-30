/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNetBits

@[expose] public section

namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

variable {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {s : ∀ x, (P x).σ} {p : ∀ x, List (P x).E}
    {r : ∀ x, Network.Row (P x).σ (P x).E}

theorem HasNet.layer (h : HasNet e P) (k : HasJob e (fun x => (P x).D) i) :
    HasRoute e P (fun x => (P x).layer (i x)) := by
  let d := read (fun x => (P x).N.vertices) e (fun x => (P x).key)
  have ih : HasNetVertex d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply h.vertices.bind
  exact h.edges Cursor.w (r := d) (Runs.input _).fst (i := fun u => i u.w)
    (s := fun u => u.item) k.capture ih

theorem HasNet.pool (h : HasNet e P) (k : HasJobs e (fun x => (P x).D) l) :
    Runs e (fun x => (P x).pool (l x)) := by
  let d := read l e (fun x => (P x).D.job)
  have ih : HasNet d (fun u => P u.w) := h.capture
  exact Scan.bind k (fun x => (P x).layer) (fun x => (P x).edge)
    (ih.layer (i := fun u => u.item) (Runs.item _ _ _))

theorem HasNet.size (h : HasNet e P) (k : HasJobs e (fun x => (P x).D) l) :
    Bound e (fun x => (P x).size (l x)) := by
  have ha := ((PolyBounded.const 2).mul h.vertices.size).add (.const 1)
  have hb := (Scan.count k).bound.mul
    (((PolyBounded.const 2).mul (h.pool k).size).add (.const 1))
  exact (Scan.count h.vertices).bound.mul
    (((PolyBounded.const 2).mul (ha.add hb)).add (.const 1))

theorem HasNet.reward (h : HasNet e P) (k : HasRoute e P p) :
    Runs e (fun x => (P x).N.rewardOf (p x)) := by
  let d := read p e (fun x => (P x).edge)
  have ih : HasStep d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  apply Runs.sum
  apply Scan.map k
  exact (h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) ih).2.1

variable [DecidableEq S]

omit [Code S] [Code F] in
theorem Net.row_lookup (B : Net S F) (R : Network.Row B.σ B.E) (v : B.σ) :
    ((B.row R).lookup (B.key v)).getD [] = B.route (Network.read R v) := by
  induction R with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨i,q⟩
    by_cases he : v = i
    · simp [row,Network.read,he]
    simpa [row,Network.read,List.lookup_cons,beq_eq_false_iff_ne.mpr he,
      beq_eq_false_iff_ne.mpr (Ne.symm he),beq_eq_false_iff_ne.mpr (B.key.injective.ne he),
      beq_eq_false_iff_ne.mpr (B.key.injective.ne (Ne.symm he))] using ih

theorem HasNetRow.lookup (h : HasNetRow e P r) (k : HasNetVertex e P s) :
    HasRoute e P (fun x => Network.read (r x) (s x)) :=
  ((Runs.lookup h k).getD (.const [])).congr fun x => (P x).row_lookup _ _

end SAP.Runtime
