/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlabUnit

@[expose] public section

/-!
# Materializing a finite family of matrix values

A table retains one highest scoring path per pair of states.
Later calls can reuse this finite list without recomputing the
search for a shorter prefix.
-/
namespace SAP.Quantitative.Trim.Matrix
variable {ι σ W : Type} [DecidableEq σ] (D : Survey σ W) (X : Instance ι)

def memo {α β : Type} [DecidableEq α] (ls : List α) (f : α → List β) :=
  let entries := ls.map fun i => (i,f i)
  fun i => ((entries.find? (fun p => decide (p.1 = i))).map Prod.snd).getD []

omit [DecidableEq σ] in
theorem memo_eq {α β : Type} [DecidableEq α] {ls : List α} {i : α}
    (hi : i ∈ ls) (f : α → List β) : memo ls f i = f i := by
  induction ls with
  | nil => simp at hi
  | cons j ls ih =>
    by_cases he : j = i
    · simp [memo,he]
    · simpa [memo,he] using ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he))

def best (ls : List (Matrix ι σ W)) :=
  tabulate D (fun a c => ((get ls.flatten a c).argmax (D.score X)).toList)

theorem best_size (ls : List (Matrix ι σ W)) :
    (best D X ls).length ≤ D.states.length * D.states.length := by
  have aux {α β : Type} (ls : List α) (f : α → Option β) :
      (ls.flatMap fun i => (f i).toList.map (fun v => (i,v))).length ≤ ls.length := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,add_comm]
      exact Nat.add_le_add ih Option.length_toList_le
  exact (aux (D.states ×ˢ D.states)
    (fun ac => (get ls.flatten ac.1 ac.2).argmax (D.score X))).trans
      (List.length_product _ _).le

variable {D X} {test : Test ι σ} {roof l r g : ℚ} {read : ℚ → σ}
    {ls : List (Matrix ι σ W)} {P : Matrix ι σ W}

theorem sound_best (h : ∀ P ∈ ls, Sound D X test roof l r P) :
    Sound D X test roof l r (best D X ls) := by
  intro a c p hp
  have hh := Option.mem_toList.mp (mem_tabulate.mp hp).2.2
  obtain ⟨P,hm,hw⟩ := List.mem_flatten.mp (mem_get.mp (List.argmax_mem hh))
  exact h _ hm _ _ _ hw

theorem Earn.best (h : Earn D X test l r P read g) (hp : P ∈ ls) :
    Earn D X test l r (Matrix.best D X ls) read g := by
  intro a c x hx hs he hm
  obtain ⟨p,hp',hp''⟩ := h _ _ _ hx hs he hm
  have hh := mem_get.mpr (List.mem_flatten.mpr ⟨_,hp,hp'⟩)
  cases ha : (get ls.flatten a c).argmax (D.score X) with
  | none => exact (List.ne_nil_of_mem hh (List.argmax_eq_none.mp ha)).elim
  | some z =>
    exact ⟨z,mem_tabulate.mpr
      ⟨(D.first hx).1,(D.last hx).1,Option.mem_toList.mpr ha⟩,
      hp''.trans (List.le_of_mem_argmax hh ha)⟩

omit [DecidableEq σ] in
theorem Earn.mono {h : ℚ} (hg : Earn D X test l r P read g) (hle : h ≤ g) :
    Earn D X test l r P read h := by
  intro a c x hx hs he hm
  obtain ⟨p,hp,hp'⟩ := hg _ _ _ hx hs he hm
  exact ⟨p,hp,(add_le_add_right hle _).trans hp'⟩

end SAP.Quantitative.Trim.Matrix
