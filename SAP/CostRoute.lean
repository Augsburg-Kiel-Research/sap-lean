/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostNetGraph
public import SAP.CellsNetworkOutput

@[expose] public section

/-! Check a proposed path against the same edge lists used for optimization. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

theorem Scan.zipPairs {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {I J : Ω → Type} {a : ∀ x, I x → A} {b : ∀ x, J x → B}
    {l : ∀ x, List (I x)} {p : ∀ x, List (J x)}
    (h : Scan e l a) (g : Scan e p b) :
    Scan e (fun x => (l x).zip (p x)) (fun x t => (a x t.1,b x t.2)) :=
  (Runs.zip h g).congr fun x => by rw [List.zip_map]; rfl

theorem Net.route_iff (B : Net S F) (l : List B.D.Label) (s : B.σ) (p : List B.E) :
    B.N.Route l s p ↔ l.length = p.length ∧
      ∀ a ∈ (l.zip p).zip (s::p.map B.N.dst), a.1.2 ∈ B.N.edges a.1.1 a.2 := by
  induction l generalizing s p with
  | nil => cases p <;> simp [Network.Route]
  | cons i l ih =>
    cases p with
    | nil => simp [Network.Route]
    | cons a p => simp [Network.Route,ih,and_left_comm]

variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F]
    {e : Ω → R} {P : Ω → Net S F}

variable [DecidableEq F] [∀ x, DecidableEq (P x).E]
    {l : ∀ x, List (P x).D.Label} {s : ∀ x, (P x).σ} {p : ∀ x, List (P x).E}

theorem HasNet.check (h : HasNet e P) (hl : HasJobs e (fun x => (P x).D) l)
    (hs : HasNetVertex e P s) (hp : HasRoute e P p) :
    Runs e (fun x => decide ((P x).N.Route (l x) (s x) (p x))) := by
  let d := read p e (fun x => (P x).edge)
  have hc : HasStep d (fun u => P u.w) (fun u => u.item) := Runs.item _ _ _
  have hx := (h.info Cursor.w (r := d) (Runs.input _).fst (a := fun u => u.item) hc).1
  have ht := Scan.mapTo hp (fun x => (P x).N.dst) (fun x => (P x).key) hx
  have hz := (Scan.zipPairs hl hp).zipPairs (ht.cons (i := s) hs)
  let L := fun x => ((l x).zip (p x)).zip (s x :: (p x).map (P x).N.dst)
  let r := read L e (fun x t => (((P x).D.job t.1.1,(P x).edge t.1.2),(P x).key t.2))
  have ha : HasStep r (fun u => P u.w) (fun u => u.item.1.2) := (Runs.item _ _ _).fst.snd
  have he := h.edges Cursor.w (r := r) (Runs.input _).fst
    (i := fun u => u.item.1.1) (s := fun u => u.item.2)
    (Runs.item _ _ _).fst.fst (Runs.item _ _ _).snd
  have hv := hz.forallMem (fun x a => a.1.2 ∈ (P x).N.edges a.1.1 a.2)
    (Scan.mem he (fun u => (P u.w).edge.injective) (i := fun u => u.item.1.2) ha)
  apply (((Scan.count hl).equal (Scan.count hp)).conj hv).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ((P x).route_iff _ _ _).symm

end SAP.Runtime
