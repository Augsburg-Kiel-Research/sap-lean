/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSets
public import SAP.ThirdAlgorithm

@[expose] public section

/-! # Encodings for dissection candidates, states and proposals -/
namespace SAP.Runtime
open Dissection

/-- A candidate has a job, its bottom, and auxiliary data distinguishing
placements with the same job and bottom. -/
structure Stock (A : Type) where
  D : Source
  I : Type
  [dec : DecidableEq I]
  C : Candidates D.X I
  note : I → A
  inj : ∀ i j, C.name i = C.name j → C.addr i = C.addr j → note i = note j → i = j

attribute [instance] Stock.dec

abbrev PointCode (A : Type) := Job × ℚ × A
abbrev RegionCode (A : Type) := List (PointCode A)
abbrev RuleCode (A : Type) := RegionCode A × List (RegionCode A)
abbrev DiskCode (A : Type) := RegionCode A × RegionCode A

namespace Stock
variable {A : Type} (P : Stock A)

def point : P.I ↪ PointCode A where
  toFun i := (P.D.job (P.C.name i),P.C.addr i,P.note i)
  inj' := by
    intro i j h
    obtain ⟨hn,ha,ht⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    exact P.inj i j (P.D.job_inj hn) ha ht

variable [Code A]

def region := pack P.point

def disk : Disk P.I ↪ DiskCode A where
  toFun d := (P.region d.inside,P.region d.boundary)
  inj' := by
    rintro ⟨s,t,p⟩ ⟨u,v,q⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    cases P.region.injective h₁
    cases P.region.injective h₂
    rfl

def rule : Rule P.I ↪ RuleCode A where
  toFun r := (P.region r.fixed,pack P.region r.children)
  inj' := by
    rintro ⟨s,t⟩ ⟨u,v⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    cases P.region.injective h₁
    cases (pack P.region).injective h₂
    rfl

def offer := P.region.prodMap P.rule
def line := P.region.prodMap P.region

end Stock

variable {Ω : Type 1} {R A : Type} [Code R] [Code A] {e : Ω → R} {P : Ω → Stock A}

abbrev HasPoint (e : Ω → R) (P : Ω → Stock A) (i : ∀ x, (P x).I) :=
  Runs e (fun x => (P x).point (i x))

abbrev HasPoints (e : Ω → R) (P : Ω → Stock A) (l : ∀ x, List (P x).I) :=
  Scan e l (fun x => (P x).point)

abbrev HasRegion (e : Ω → R) (P : Ω → Stock A) (s : ∀ x, Region (P x).I) :=
  HasSet e (fun x => (P x).point) s

abbrev HasRegions (e : Ω → R) (P : Ω → Stock A) (l : ∀ x, List (Region (P x).I)) :=
  Scan e l (fun x => (P x).region)

abbrev HasRule (e : Ω → R) (P : Ω → Stock A) (r : ∀ x, Rule (P x).I) :=
  Runs e (fun x => (P x).rule (r x))

abbrev HasRules (e : Ω → R) (P : Ω → Stock A) (l : ∀ x, List (Rule (P x).I)) :=
  Scan e l (fun x => (P x).rule)

abbrev HasDisks (e : Ω → R) (P : Ω → Stock A) (l : ∀ x, List (Disk (P x).I)) :=
  Scan e l (fun x => (P x).disk)

abbrev HasOffers (e : Ω → R) (P : Ω → Stock A) (l : ∀ x, Proposals (P x).I) :=
  Scan e l (fun x => (P x).offer)

abbrev HasRow (e : Ω → R) (P : Ω → Stock A) (r : ∀ x, Dissection.Row (P x).I) :=
  Scan e r (fun x => (P x).line)

variable {i j : ∀ x, (P x).I} {s : ∀ x, Region (P x).I}

theorem HasPoint.name (h : HasPoint e P i) :
    HasJob e (fun x => (P x).D) (fun x => (P x).C.name (i x)) := h.fst

theorem HasPoint.addr (h : HasPoint e P i) :
    Runs e (fun x => (P x).C.addr (i x)) := h.snd.fst

theorem HasPoint.weight (h : HasPoint e P i) :
    Runs e (fun x => (P x).C.weight (i x)) := h.name.profit

theorem HasPoint.ok (h : HasPoint e P i) (k : HasPoint e P j) :
    Runs e (fun x => decide ((P x).C.ok (i x) (j x))) := by
  have a := h.name
  have b := k.name
  exact (a.eq b).compl.conj ((a.meet b).imp
    (((h.addr.add a.height).le k.addr).disj ((k.addr.add b.height).le h.addr)))

theorem HasPoint.ne [DecidableEq A] (h : HasPoint e P i) (k : HasPoint e P j) :
    Runs e (fun x => decide (i x ≠ j x)) :=
  (h.equal k).compl.congr fun _ => by simp

theorem HasRegion.weight (h : HasRegion e P s) :
    Runs e (fun x => (s x).sum (P x).C.weight) := by
  apply HasSet.sum h
  exact HasPoint.weight (e := setRead s e (fun x => (P x).point)) (P := fun u => P u.w) (i := fun u => u.item) HasSet.item

theorem HasRegion.answer (h : HasRegion e P s) (hd : HasInput e (fun x => (P x).D)) :
    HasAnswer e (fun x => (P x).D) (fun x => (P x).C.answer (s x)) := by
  let ctx := read (fun x => (P x).D.ids) e (fun x => (P x).D.job)
  let Q := fun u : Cursor (fun x => (P x).D.ids) => P u.w
  have hi : HasJob ctx (fun u => (Q u).D) (fun u => u.item) := HasJobs.item
  have hs : HasRegion ctx Q (fun u => s u.w) := h.capture
  let ctx' := setRead (fun u => s u.w) ctx (fun u => (Q u).point)
  have hj : HasPoint ctx' (fun u => Q u.w) (fun u => u.item) := HasSet.item
  have eq := hj.name.eq hi.capture
  unfold HasAnswer Source.answer
  apply hd.tab
  apply Runs.pair
  · apply (HasSet.existsMem hs (fun u j => (Q u).C.name j = u.item) eq).congr
    intro u
    simp [Candidates.answer,Q]
  · apply HasSet.sum hs
    exact eq.branch hj.addr (.const 0)

end SAP.Runtime
