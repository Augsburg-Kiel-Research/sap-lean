/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTinyStore

@[expose] public section

/-! Assemble a recursive entry from the chosen sequence of marks, the
stored gap solutions, and the tasks assigned to cells at this level. -/
namespace SAP.Tiny.Layer
open Cells Finset

variable {ι : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (r : ℚ) (a : ℕ) (g : ℤ)
    [DecidableEq ι] (l u : ℕ) (H : Table ι)

def weave : Option (Mark ι) → List (Mark ι) → Answer ι
  | p,[] => H (left T l p) u
  | p,j::js =>
    join (H (left T l p) (T.first j.1))
      (join (item X j) (weave (some j) js))

def Higher := ∀ l' u' : ℕ, l' ≤ u' → u' ≤ m → Stored T r a (g+1) l' u' (H l' u')

omit [DecidableEq ι] in
theorem empty (hh : Higher T r a g H) (hl : l ≤ u) (hu : u ≤ m) :
    Stack T r a g l u [] (H l u) := by
  have h := hh _ _ hl hu
  refine ⟨⟨h.valid,h.range,fun i hi j hj => h.safe i hi j (by omega)⟩,by simp,?_⟩
  exact fun i hi => .inr ⟨by simp,h.safe _ hi g (by omega)⟩

theorem weave_spec (hh : Higher T r a g H) (hu : u ≤ m) (p : Option (Mark ι))
    (js : List (Mark ι)) (hp : left T l p ≤ u)
    (ho : (program T r a g l u H).ordered js)
    (hfirst : ∀ j ∈ js, left T l p ≤ T.first j.1) :
    Stack T r a g (left T l p) u js (weave T l u H p js) ∧
      X.value (weave T l u H p js).tasks = (program T r a g l u H).prize p js := by
  induction js generalizing p with
  | nil => exact ⟨empty T r a g _ _ H hh hp hu,rfl⟩
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ho.2
    have hj : fits T r a g l u j := of_decide_eq_true (ho.1 _ List.mem_cons_self)
    have h₁ := hfirst _ List.mem_cons_self
    have h₂ : T.first j.1 ≤ T.last j.1+1 := (T.length _).trans (Nat.le_succ _)
    have h₃ : T.last j.1+1 ≤ u := hj.1.2
    obtain ⟨hs,hv⟩ := ih (some j) h₃
      ⟨fun _ h => ho.1 _ (List.mem_cons_of_mem _ h),hb⟩ ha
    obtain ⟨hs',hv'⟩ := stack_join (single hj) hs h₂ h₃
    obtain ⟨hs'',hv''⟩ := stack_join (empty T r a g _ _ H hh h₁ ((h₂.trans h₃).trans hu))
      hs' h₁ (h₂.trans h₃)
    refine ⟨hs'',?_⟩
    rw [weave,hv'',hv',hv,Marks.prize]
    have hi : X.value (item X j).tasks = X.profit j.1 := by simp [item,Instance.value]
    rw [hi,← add_assoc]
    rfl

variable [Fintype ι]

def entry (hr : 2*r ≤ X.capacity) : Answer ι :=
  let b := solve T r a g hr l u H
  combine (weave T l u H none b.marks) (assigned b.cell) b.addr

theorem clear (hr : 2*r ≤ X.capacity)
    (hs : Stack T r a g l u (solve T r a g hr l u H).marks
      (weave T l u H none (solve T r a g hr l u H).marks)) :
    let b := solve T r a g hr l u H
    let B := board T r a g
    let W := weave T l u H none b.marks
    ∀ i c, b.cell i = some c → Free X B.lo B.width W i c := by
  let b := solve T r a g hr l u H
  let P := program T r a g l u H
  let W := weave T l u H none b.marks
  have hv := valid T r a g hr l u H
  intro b' B W' i c hi
  obtain ⟨hp,⟨j,hj,hij⟩,ho⟩ := hv.permission i c hi
  have hit : X.Meet i j.1 := (P.hits_iff i j).mp hij
  have hn : r < room X i := (of_decide_eq_true
    (show decide (contained T l u i ∧ r < room X i) from hp)).2
  constructor
  · intro hm
    rcases hs.kinds _ hm with ⟨q,hq,eq,_⟩ | ⟨hno,_⟩
    · have hq' : fits T r a g l u q := of_decide_eq_true (hv.sequence.1 q hq)
      exact hn.not_ge (eq ▸ hq'.2.2.1)
    · exact hno j hj hit
  · intro t ht hm
    rcases hs.kinds _ ht with ⟨q,hq,rfl,hz⟩ | ⟨_,hopen⟩
    · change protects X q.1 (W.addr q.1) (index r a g c).val
      rw [show W.addr q.1 = bottom X q from hz]
      exact location (of_decide_eq_true (ho q hq ((P.hits_iff i q).mpr hm)))
    · exact hopen _ (index r a g c).property

theorem entry_spec (hr : 2*r ≤ X.capacity) (hh : Higher T r a g H) (hl : l ≤ u) (hu : u ≤ m) :
    let b := solve T r a g hr l u H
    let P := program T r a g l u H
    Stored T r a g l u (entry T r a g l u H hr) ∧
      X.value (entry T r a g l u H hr).tasks = P.prize none b.marks + X.value (assigned b.cell) := by
  let b := solve T r a g hr l u H
  let W := weave T l u H none b.marks
  have hv := valid T r a g hr l u H
  have hfirst (j : Mark ι) (hj : j ∈ b.marks) : l ≤ T.first j.1 :=
    (show fits T r a g l u j from of_decide_eq_true (hv.sequence.1 j hj)).1.1
  obtain ⟨hs,hval⟩ := weave_spec T r a g l u H hh hu none b.marks hl hv.sequence hfirst
  have hc := clear T r a g l u H hr hs
  obtain ⟨hvalid,he⟩ := combine_valid (lo := (board T r a g).lo) (w := (board T r a g).width)
    hs.valid hv.fits (by
      intro i hi
      obtain ⟨c,hc'⟩ := (assigned_iff b.cell i).mp hi
      exact ⟨c,hc i c hc',hv.bounds i c hc'⟩)
  rw [hval] at he
  refine ⟨⟨hvalid,?_,?_⟩,he⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact hs.range _ h
    · obtain ⟨c,hc'⟩ := (assigned_iff b.cell i).mp h
      exact (of_decide_eq_true (show decide (contained T l u i ∧ r < room X i) from
        (hv.permission i c hc').1)).1
  · intro i hi z hz p hp
    change protects X i (if i ∈ W.tasks then W.addr i else b.addr i) p
    rcases mem_union.mp hi with h|h
    · rw [ite_eq_left h]
      exact hs.safe i h z hz p hp
    · obtain ⟨c,hc'⟩ := (assigned_iff b.cell i).mp h
      rw [ite_eq_right (hc i c hc').1]
      obtain ⟨hb,ht⟩ := hv.bounds _ _ hc'
      rcases across_groups hr hz hp (index r a g c).property with hs'|hs'
      · exact .inl (hs'.trans hb)
      · exact .inr (ht.trans hs')

end SAP.Tiny.Layer
