/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostRoute

@[expose] public section

/-! Checking permissions at the arrival of a job and on the remainder of its lifetime. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

theorem Net.permitted (B : Net S F) {m : ℕ} (T : Schedule B.D.X m)
    (i : B.D.Label) (c : Fin B.k) (l : List B.D.Label) (p : List B.E) :
    B.N.permitted T i c l p =
      (decide (i ∈ l) &&
      (((p.drop (l.idxOf i)).take 1).any (fun a => B.N.allowed a c) &&
      (p.drop (l.idxOf i+1)).all fun a => decide (T.last i < B.N.limit a c))) := by
  induction l generalizing p with
  | nil => cases p <;> simp [Network.permitted]
  | cons j l ih =>
    cases p with
    | nil => simp [Network.permitted]
    | cons a p =>
      by_cases h : i = j
      · subst j; simp [Network.permitted]
      · simp [Network.permitted,h,Ne.symm h,ih]

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

variable {m : Ω → ℕ} (T : ∀ x, Schedule (P x).D.X (m x))
    {l : ∀ x, List (P x).D.Label} {i : ∀ x, (P x).D.Label}
    {c : ∀ x, Fin (P x).k} {p : ∀ x, List (P x).E}

theorem HasNet.allowed (h : HasNet e P) (hp : HasRoute e P p)
    (hc : Runs e (fun x => (c x).val)) :
    Runs e (fun x => (p x).any fun a => (P x).N.allowed a (c x)) := by
  let d := read p e (fun x => (P x).edge)
  have he : HasStep d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have g := (h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) he).2.2.2
  exact Scan.any hp _ (HasColumns.apply g (i := fun u : Cursor p => c u.w) hc.capture)

theorem HasNet.limits (h : HasNet e P) (hp : HasRoute e P p)
    (hc : Runs e (fun x => (c x).val)) {t : Ω → ℕ} (ht : Runs e t) :
    Runs e (fun x => (p x).all fun a => decide (t x < (P x).N.limit a (c x))) := by
  let d := read p e (fun x => (P x).edge)
  have he : HasStep d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have g := (h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) he).2.2.1
  apply Scan.all hp
  exact ht.capture.ltN (HasColumns.apply g (i := fun u : Cursor p => c u.w) hc.capture)

theorem HasNet.permitted (h : HasNet e P) (hl : HasJobs e (fun x => (P x).D) l)
    (hp : HasRoute e P p) (hi : HasJob e (fun x => (P x).D) i)
    (hc : Runs e (fun x => (c x).val)) (ht : Runs e (fun x => (T x).last (i x))) :
    Runs e (fun x => (P x).N.permitted (T x) (i x) (c x) (l x) (p x)) := by
  have hn := Scan.idxOf hl (i := i) (fun x => (P x).D.job_inj) hi
  have hm := Scan.mem hl (i := i) (fun x => (P x).D.job_inj) hi
  have ha := h.allowed (c := c) (Scan.take (Scan.drop hp hn) (.const 1)) hc
  have hb := h.limits (c := c) (Scan.drop hp (hn.plus (.const 1))) hc ht
  exact (hm.and (ha.and hb)).congr fun x => ((P x).permitted _ _ _ _ _).symm

end SAP.Runtime
