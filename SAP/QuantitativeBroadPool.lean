/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadCombine

@[expose] public section

/-!
# Path tables with an integer objective

Tables retain the largest path payment separately for every
attainable integer score and pair of endpoint states.
-/
namespace SAP.Quantitative.Trim.Broad

abbrev Pool (ι σ W : Type) := List ((σ × σ) × Entry ι W)

namespace Trial
variable {ι σ W : Type} [Fintype ι] (T : Trial ι σ W)
  (l r : ℚ) (P : Pool ι σ W) (read : ℚ → σ)

def Safe := ∀ a b e, ((a,b),e) ∈ P → T.Valid l r a b e

def Gain (k : ℕ) :=
  ∀ a b x, T.D.Path l r a b x → T.D.short x →
    (∀ z, l ≤ z → z ≤ r → read z = T.D.atHeight a b x z) →
    ∃ e, ((a,b),e) ∈ P ∧ k ≤ e.k ∧ T.D.pay x ≤ T.D.pay e.x

def tab (f : σ → σ → List (Entry ι W)) : Pool ι σ W :=
  (T.D.states ×ˢ T.D.states).flatMap (fun ac => (f ac.1 ac.2).map (fun v => (ac,v)))

def blank := T.tab (fun a b => (T.D.options l r a b).map empty)

variable {T l r P read} {a b : σ} {e : Entry ι W} {k m : ℕ}

omit [Fintype ι] in
theorem mem_tab {f : σ → σ → List (Entry ι W)} :
    ((a,b),e) ∈ T.tab f ↔ a ∈ T.D.states ∧ b ∈ T.D.states ∧ e ∈ f a b := by
  simp [tab,and_assoc]

theorem safe_blank (hl : l ≤ r) : T.Safe l r (T.blank l r) := by
  intro a b e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (mem_tab.mp he).2.2
  exact empty_valid (T.D.valid hx) hl

omit [Fintype ι] in
theorem gain_blank : T.Gain l r (T.blank l r) read 0 := by
  intro a b x hx hs _
  obtain ⟨y,hy,hp⟩ := T.D.realize hx hs
  exact ⟨empty y,mem_tab.mpr
    ⟨(T.D.first hx).1,(T.D.last hx).1,List.mem_map.mpr ⟨_,hy,rfl⟩⟩,le_rfl,hp⟩

omit [Fintype ι] in
theorem Gain.mono (h : T.Gain l r P read k) (hm : m ≤ k) : T.Gain l r P read m := by
  intro a b x hx hs hz
  obtain ⟨e,he,hk,hp⟩ := h _ _ _ hx hs hz
  exact ⟨e,he,hm.trans hk,hp⟩

variable [DecidableEq σ]

def get (P : Pool ι σ W) (a b : σ) :=
  (P.filter (fun p => decide (p.1 = (a,b)))).map Prod.snd

omit [Fintype ι] in
theorem mem_get : e ∈ get P a b ↔ ((a,b),e) ∈ P := by simp [get]

def compact (T : Trial ι σ W) (ls : List (Pool ι σ W)) :=
  T.tab fun a b => (List.range (budget ι + 1)).flatMap fun k =>
    (((get ls.flatten a b).filter (fun e => decide (e.k = k))).argmax
      (fun e => T.D.pay e.x)).toList

variable {ls : List (Pool ι σ W)}

theorem compact_size (T : Trial ι σ W) (ls : List (Pool ι σ W)) :
    (T.compact ls).length ≤ T.D.states.length * T.D.states.length * (budget ι + 1) := by
  have aux {α β : Type} (ls : List α) (f : α → List β) (k : ℕ)
      (h : ∀ i, (f i).length ≤ k) : (ls.flatMap f).length ≤ ls.length * k := by
    induction ls with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (h i)
  unfold compact tab
  rw [← List.length_product T.D.states T.D.states]
  apply aux
  intro i
  rw [List.length_map]
  refine (aux _ _ 1 (fun _ => Option.length_toList_le)).trans ?_
  simp

theorem safe_compact (h : ∀ P ∈ ls, T.Safe l r P) : T.Safe l r (T.compact ls) := by
  intro a b e he
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp (mem_tab.mp he).2.2
  have hh := (List.mem_filter.mp (List.argmax_mem (Option.mem_toList.mp hk))).1
  obtain ⟨P,hP,hp⟩ := List.mem_flatten.mp (mem_get.mp hh)
  exact h _ hP _ _ _ hp

theorem Gain.compact (h : T.Gain l r P read k) (hs : T.Safe l r P) (hp : P ∈ ls) :
    T.Gain l r (T.compact ls) read k := by
  intro a b x hx hs' hz
  obtain ⟨e,he,hk,hg⟩ := h _ _ _ hx hs' hz
  have hm := mem_get.mpr (List.mem_flatten.mpr ⟨_,hp,he⟩)
  let es := (get ls.flatten a b).filter fun f => decide (f.k = e.k)
  have he' : e ∈ es := List.mem_filter.mpr ⟨hm,by simp⟩
  cases ha : es.argmax (fun f => T.D.pay f.x) with
  | none => exact (List.ne_nil_of_mem he' (List.argmax_eq_none.mp ha)).elim
  | some z =>
    have hk' : z.k = e.k := of_decide_eq_true (List.mem_filter.mp (List.argmax_mem ha)).2
    exact ⟨z,mem_tab.mpr ⟨(T.D.first hx).1,(T.D.last hx).1,List.mem_flatMap.mpr
       ⟨e.k,List.mem_range.mpr (Nat.lt_succ_iff.mpr (hs _ _ _ he).count),Option.mem_toList.mpr ha⟩⟩,
       hk.trans hk'.ge,hg.trans (by have hw := List.le_of_mem_argmax he' ha; exact hw)⟩

end Trial
end SAP.Quantitative.Trim.Broad
