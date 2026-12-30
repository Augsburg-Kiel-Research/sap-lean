/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimePlay

@[expose] public section

/-! # Changing the profit guess without changing the schedule or columns -/
namespace SAP.Runtime
open Cells

variable {Ω Γ : Type 1} {R S A : Type} [Code R] [Code S] [Code A]
    {e : Ω → R} {D : Ω → Source} {m k : Ω → ℕ}
    {C : ∀ x, Fixed.Config (D x).X (m x) (k x)}


variable {l : ∀ x, List (D x).Label}

theorem HasConfig.selected (h : HasConfig e D C)
    (price : Runs e (fun x => ((C x).select (l x)).P)) :
    HasConfig e D (fun x => (C x).select (l x)) := by
  have prop (x : Ω) : ((C x).select (l x)).η = (C x).η ∧
      ((C x).select (l x)).N = (C x).N ∧
      ((C x).select (l x)).T = (C x).T ∧
      ((C x).select (l x)).width = (C x).width ∧
      ((C x).select (l x)).permit = (C x).permit := by
    rcases (C x).selected (l x) with he|⟨j,_,he⟩ <;> rw [he] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨η,hp,hu,hη⟩ := h.accuracy
  refine ⟨h.data,h.times,h.columns,⟨η,hp,hu,fun x => (prop x).1.trans (hη x)⟩,
    price,h.padded.congr (fun x => (prop x).2.1.symm),?_,?_,?_,?_,?_⟩
  · exact h.ids.congr fun x => by simp only [(prop x).2.2.1]
  · exact h.first.congr fun x => by simp only [(prop x).2.2.1]
  · exact h.last.congr fun x => by simp only [(prop x).2.2.1]
  · exact h.width.congr fun x => by simp only [(prop x).2.2.2.1]
  · intro Γ T _ p r k i c hi hc
    exact (h.permit p k (c := c) hi hc).congr fun x => by simp only [(prop (p x)).2.2.2.2]

theorem HasConfig.selection (h : HasConfig e D C) (hl : HasJobs e D l)
    (value : ∀ {Γ : Type 1} {S : Type} [Code S] (p : Γ → Ω) {r : Γ → S}
      {C' : ∀ x, Fixed.Config (D (p x)).X (m (p x)) (k (p x))},
      HasConfig r (fun x => D (p x)) C' →
      Runs r (fun x => (D (p x)).X.value (C' x).answer)) :
    HasConfig e D (fun x => (C x).select (l x)) := by
  let state := fun x (u : List (D x).Label) => ((C x).select u.reverse).P
  let ls := fun x => (l x).reverse
  let r := stepInput ls e (fun x => (D x).job) state
  let d := fun u : Tick ls => D u.w
  have c : HasConfig r d (fun u => C u.w) := h.base Tick.w (Runs.input r).fst.fst
  have old := c.selected (l := fun u => u.seen.reverse) (Runs.before (s := state))
  have hi : HasJob r d (fun u => u.item) := Runs.current
  have new := c.guess hi
  have next : Runs r (fun t => state t.w (t.seen ++ [t.item])) := by
    apply (((value Tick.w old).le (value Tick.w new)).branch new.price old.price).congr
    intro t
    simp only [state,List.reverse_append,List.reverse_singleton,List.singleton_append,
      Fixed.Config.select,Fixed.Config.better]
    split <;> rfl
  have size := h.price.size.add hl.size
  apply h.selected
  refine (Scan.fold hl.rev state h.price next size ?_).congr ?_
  · intro x u hu
    unfold state
    rcases (C x).selected u.reverse with he|⟨i,hi,he⟩
    · rw [he]; exact Nat.le_add_right _ _
    · rw [he]
      have hm : i ∈ l x := List.mem_reverse.mp (hu.subset (List.mem_reverse.mp hi))
      have b := bits_mem (List.mem_map_of_mem hm (f := (D x).job))
      apply Nat.le_add_left_of_le
      apply le_trans _ b
      unfold Source.job Source.row
      simp only [bits_pair]
      change bits ((D x).X.profit i) ≤ _
      omega
  · intro x
    simp [state]

end SAP.Runtime
