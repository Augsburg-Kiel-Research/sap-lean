/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeFlowNext

@[expose] public section

/-! A marked trial only inspects the route and selected tasks of each old entry. Erasing all old addresses yields a uniform polynomial bound for newly generated addresses. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 1024
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {F : Ω → Flow A}
    {i j : ∀ x, (F x).E}
    {s t : ∀ x, Option (F x).E} {n : Ω → ℤ}
    {l : ∀ x, List (F x).E} {v : ∀ x, (F x).Sol}
    {b : ∀ x, Option (F x).Sol} {g : ∀ x, (F x).Table}

open Rows.Bands
namespace Flow
variable (P : Flow A)

def erase (g : P.Table) : P.Table := fun s t => (g s t).map fun v =>
  ⟨v.route,⟨v.body.tasks,fun _ => 0⟩⟩

omit [Code A] in
theorem erase_price (g : P.Table) : P.L.price (P.erase g) = P.L.price g := by
  funext s t
  unfold Layers.price erase
  cases g s t <;> rfl

omit [Code A] in
theorem erase_compact {g : P.Table} {l : List ℤ} (hg : P.L.Safe l g) :
    P.Compact (bits (0:ℚ)) (P.erase g) := by
  intro s t v hv
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨P.route_bound hg (s := s) (t := t) (v := u) hu,fun _ => le_rfl⟩

def CoordBound (b : ℕ) := ∀ g, ∀ l, P.L.Safe l g →
  ∀ s t n, n ∈ P.L.tags → ∀ hl i, bits ((P.band g s t n hl).body.addr i) ≤ b

end Flow

structure Probe (F : Ω → Flow A) where
  w : Ω
  g : (F w).Table
  l : List ℤ
  safe : (F w).L.Safe l g
  s : Option (F w).E
  t : Option (F w).E
  n : ℤ
  tag : n ∈ (F w).L.tags
  lower : 0 ≤ lo (F w).D.X n

def Probe.code (e : Ω → R) (F : Ω → Flow A) (v : Probe F) :=
  (e v.w,v.n,(F v.w).pairKey (v.s,v.t),(F v.w).row ((F v.w).erase v.g))

def probeLimit (e : Ω → R) (F : Ω → Flow A) (x : Ω) :=
  2 * bits (e x) + 1 + (2 * bits (F x).L.tags + 1 +
    (2 * (F x).keyLimit + 1 + (F x).rowLimit (bits (0:ℚ))))

theorem Probe.limit (v : Probe F) :
    bits (v.code e F) ≤ probeLimit e F v.w := by
  simp only [code,probeLimit,bits_pair]
  have hk := (F v.w).key_bits (v.s,v.t)
  have hn := bits_mem v.tag
  have hg := (F v.w).row_bits _ _ ((F v.w).erase_compact v.safe)
  omega

variable [DecidableEq A]
open Turing.MultiTapeTM

theorem HasFlow.probe (h : HasFlow e F) :
    HasResult (Probe.code e F) (fun u => (F u.w).D) (fun u => (F u.w).key)
      (fun u => (F u.w).band u.g u.s u.t u.n u.lower) := by
  let c := Probe.code e F
  have hc : HasFlow c (fun u => F u.w) := h.pull Probe.w (Runs.input c).fst
  have hg : HasStore c (fun u => F u.w) (fun u => (F u.w).erase u.g) :=
    (Runs.input c).snd.snd.snd
  have hs : HasEnd c (fun u => F u.w) (fun u => u.s) := (Runs.input c).snd.snd.fst.fst
  have ht : HasEnd c (fun u => F u.w) (fun u => u.t) := (Runs.input c).snd.snd.fst.snd
  apply (hc.band hg hs ht (n := Probe.n) (Runs.input c).snd.fst Probe.lower).congr
  intro u
  simp only [Flow.band,Flow.erase_price]


theorem HasFlow.coordBound (h : HasFlow e F) :
    ∃ b, Bound e b ∧ ∀ x, bits (0:ℚ) ≤ b x ∧ (F x).CoordBound (b x) := by
  obtain ⟨c,d,hc⟩ := h.probe.size.exists_le
  have hp : Bound e (probeLimit e F) := by
    have hh := ((PolyBounded.const 2).mul (Runs.input e).size).add (.const 1)
    have ht := ((PolyBounded.const 2).mul h.tags.size).add (.const 1)
    have hk := ((PolyBounded.const 2).mul h.keys.size).add (.const 1)
    exact hh.add (ht.add (hk.add (h.rowLimit (.const _))))
  let b := fun x => c * (probeLimit e F x + 1)^d + bits (0:ℚ)
  refine ⟨b,((PolyBounded.const c).mul ((hp.add (.const 1)).pow d)).add (.const _),
    fun x => ⟨Nat.le_add_left _ _,?_⟩⟩
  intro g r hg s t n hn hl i
  let v : Probe F := ⟨x,g,r,hg,s,t,n,hn,hl⟩
  let y := (F x).band g s t n hl
  have ha := (F x).addr_bits ⟨y.marks,y.body⟩ i
  exact ha.trans ((hc v).trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.add_le_add_right (v.limit (e := e)) 1) d)).trans (Nat.le_add_right _ _)))

end Low

end SAP.Runtime
