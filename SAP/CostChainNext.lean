/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostPoolRows

@[expose] public section

/-! A nonempty suffix can become a chain state only if it occurs in the catalogue. -/
namespace SAP.Runtime
open Cells Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S F : Type}

variable {V : Type}
open scoped Low
open Quantitative.Path.Slots
variable {Ω Γ : Type 1} {R T : Type} [Code R] [Code T] [Code S] [Code F] [Code V]
    {e : Ω → R} {P : Ω → ClockGraph S F V}

variable {B : ∀ x, Board (P x).D.X (P x).m (P x).k}
    {s : ∀ x, (P x).σ} {a : ∀ x, (P x).Arc} {i : ∀ x, (P x).D.Label}
    {j : ∀ x, Label (P x).D.Label (P x).m}

variable {n : Ω → ℕ} {rows : ∀ x, Fin (n x) → Chains.Row (P x).σ (P x).E}
    {keep : ∀ x, (P x).E → Bool} {ts : ∀ x, List (Fin (P x).m)}

variable {t : ∀ x, Fin (P x).m} {z : ∀ x, Chains.State (rows x)}
    {w : ∀ x, Chains.Ticket (P x).E (n x)}

theorem HasChains.accept (h : HasChains e P keep rows)
    (hz : Runs e (fun x => (P x).state (rows x) (z x))) :
    Runs e (fun x => ((P x).chain (keep x) (rows x)).G.accepts (z x)) := by
  have ha : HasSum e (fun x => (P x).key) (fun x => (P x).tailKey (rows x)) z := hz
  apply ha.byCases (fun x => ((P x).chain (keep x) (rows x)).G.accepts)
  · let d := read (fun x => (z x).getLeft?.toList) e (fun x => (P x).key)
    exact h.clock.accept Cursor.w (r := d) (Runs.input _).fst (s := fun u => u.item) (Runs.item _ _ _)
  · exact .const false

theorem HasChains.dest [DecidableEq F] (h : HasChains e P keep rows)
    (hw : Runs e (fun x => (P x).ticket (n x) (w x))) :
    Runs e (fun x => (P x).state (rows x)
      (Chains.next (P x).G (rows x) (w x).1 (w x).2.1)) := by
  have hs : Scan e (fun x => (w x).2.1) (fun x => (P x).edge) := hw.snd.fst
  have hd := (h.clock.info id (Runs.input e) (a := fun x => (w x).1) hw.fst).1
  have he := Scan.mem h.pool (fun x => (P x).stepsKey.injective) (i := fun x => (w x).2.1) hs
  have hn : Runs e (fun x => decide ((w x).2.1 ≠ [])) := by
    apply (hs.equal (.const [])).negBool.congr
    intro x; simp
  apply ((hn.conj he).branch ((Runs.const []).pair hs.single)
    (hd.single.pair (.const []))).congr
  intro x
  dsimp only [Chains.next]
  split <;> split
  · rfl
  · rename_i h₁ h₂
    exact (h₂ (by simpa using h₁)).elim
  · rename_i h₁ h₂
    exact (h₁ (by simpa using h₂)).elim
  · rfl

theorem HasChains.bonus (h : HasChains e P keep rows)
    (hw : Runs e (fun x => (P x).ticket (n x) (w x))) :
    Runs e (fun x => (w x).2.2.elim 0 (fun j => (rows x j).credit)) := by
  let d := read (fun x => (w x).2.2.toList) e (fun x => tickKey (n x))
  have hc : HasChains d (fun u => P u.w) (fun u => keep u.w) (fun u => rows u.w) := h.capture
  have ht : HasMaybe e (fun x => tickKey (n x)) (fun x => (w x).2.2) := hw.snd.snd
  exact ht.elim (.const 0) _ (hc.line (j := fun u => u.item) (Runs.item _ _ _)).snd.snd

end SAP.Runtime
