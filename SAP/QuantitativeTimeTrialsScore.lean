/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTimeTrialsData

@[expose] public section

/-! Scoring a route by charging each adjacent pair once. -/
namespace SAP.Runtime
open Finset

open Quantitative Cells
open Quantitative.Path
namespace Low
set_option synthInstance.maxSize 512
variable {Ω Γ : Type 1} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ} {T : ∀ x, Schedule (D x).X (m x)}
    {E : Ω → Type} {a : ∀ x, E x ↪ A}
    {P : ∀ x, Slots.Trial (D x).Label (E x) (m x)} {n : Ω → ℤ}
    {u : ∀ x, Slots.Result (D x).Label (E x)}


private theorem prize_eq {E ι : Type} {m : ℕ} (p : Slots.Trial ι E m) (i : Option E) (l : List E) :
    p.prize i l = (((i :: l.map some).zip (l.map some ++ [none])).map
      (fun z => p.gap z.1 z.2)).sum + (l.map p.gain).sum := by
  induction l generalizing i with
  | nil => simp [Slots.Trial.prize]
  | cons j l ih =>
    rw [Slots.Trial.prize,ih]
    simp only [List.map_cons,List.cons_append,List.zip_cons_cons,List.sum_cons]
    ring

private theorem zip_scan {I J : Ω → Type} {l : ∀ x, List (I x)} {r : ∀ x, List (J x)}
    {f : ∀ x, I x → A} {g : ∀ x, J x → B} (h : Scan e l f) (k : Scan e r g) :
    Scan e (fun x => (l x).zip (r x)) (fun x z => (f x z.1,g x z.2)) := by
  apply (h.zip k).congr
  intro x
  dsimp only
  generalize l x = u
  generalize r x = v
  induction u generalizing v with
  | nil => simp
  | cons i u ih => cases v <;> simp [ih]

theorem HasTrial.prize (h : HasTrial e D T a P) {l : ∀ x, List (E x)}
    (hl : Scan e l (fun x => a x)) :
    Runs e (fun x => (P x).prize none (l x)) := by
  let k := fun x => singletonKey (a x)
  let v := fun x => (l x).map some
  have hh : Scan e v (fun x => k x) := Scan.mapTo hl _ _ (Runs.item _ _ _).single
  have hn : Scan e (fun _ => [none]) (fun x => k x) := Runs.const [[]]
  have hs := zip_scan (Scan.cons hh (i := fun _ => none) (.const [])) (Scan.append hh hn)
  let c := read (fun x => (none :: v x).zip (v x ++ [none])) e (fun x z => (k x z.1,k x z.2))
  let d := read l e (fun x => a x)
  have hc := Scan.map hs (fun x z => (P x).gap z.1 z.2)
    (h.gap Cursor.w (Runs.input c).fst (i := fun y => y.item.1) (j := fun y => y.item.2)
      (Runs.item _ _ _).fst (Runs.item _ _ _).snd)
  have hg := Scan.map hl (fun x => (P x).gain)
    (h.info Cursor.w (Runs.input d).fst (i := fun y => y.item) (Runs.item _ _ _)).2.2
  exact (hc.sum.add hg.sum).congr fun x => (prize_eq _ _ _).symm

theorem HasTrial.score (h : HasTrial e D T a P) (hu : HasResult e D a u) :
    Runs e (fun x => Slots.Trial.score (D x).X (P x) (u x)) := by
  have hb : HasAnswer e D (fun x => (u x).body) := hu.snd
  exact (h.prize (l := fun x => (u x).marks) hu.fst).add (hb.value h.times.data)

end Low

end SAP.Runtime
