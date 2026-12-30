/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineMedian

@[expose] public section

/-!
# Correctness of the median-mark machine

The trace of a subtree starts with the group of the pivot, followed
by both children in order. Collecting these traces gives exactly the
two lists computed by the recursive definition.
-/

namespace DSA.Machine.Boxing.Median

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b : ℕ} (s : ℕ)

def task (b : ℕ) (ms : List ℚ) (xs : List ι) : Task := ((b,s),ms,xs.map (item X tag))

theorem active_item (m : ℚ) (i : ι) :
    atTime m (item X tag i) = Box.active X m i := by
  simp [atTime,item,Box.active,Instance.Active]
  rfl

theorem children_task {ms rs : List ℚ} {m : ℚ} (xs : List ι)
    (hd : ms.drop (ms.length/2) = m::rs) :
    let rem := xs.filter (fun i => !Box.active X m i)
    children (task X tag s b ms xs) =
      [task X tag s b (ms.take (ms.length/2)) (rem.filter (Box.before X m)),
       task X tag s b rs (rem.filter (fun i => !Box.before X m i))] := by
  have hn : ms.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; simp at hd)
  have he : pivot ms = m := by rw [pivot,hd]; rfl
  simp only [children,task,hn,Bool.false_eq_true,↓reduceIte,he,hd,List.tail_cons,
    List.filter_map,Function.comp_def,active_item]
  rfl

theorem work_task (hb : 0 < b) {ms rs : List ℚ} {m : ℚ} (xs : List ι)
    (hd : ms.drop (ms.length/2) = m::rs) :
    work (task X tag s b ms xs) =
      represent X tag (Box.cohort X b s (xs.filter (Box.active X m))) := by
  have hn : ms.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; simp at hd)
  have he : pivot ms = m := by rw [pivot,hd]; rfl
  simp only [work,task,hn,Bool.false_eq_true,↓reduceIte,he,List.filter_map,
    Function.comp_def,active_item]
  exact group_spec X tag hb s _

theorem collect_join {l r : List Group} {g h : Box.Cohort ι}
    (hl : collect l = represent X tag g) (hr : collect r = represent X tag h) :
    collect (l ++ r) = represent X tag (g.join h) := by
  obtain ⟨hl,hl'⟩ := Prod.mk.inj hl
  obtain ⟨hr,hr'⟩ := Prod.mk.inj hr
  simp only [collect,represent,Box.Cohort.join,List.flatMap_append,List.map_append,hl,hr,hl',hr']

theorem traversal (hb : 0 < b) (root : Task) (d : ℕ) {ms : List ℚ} (hlen : ms.length < 2 ^ d)
    (xs : List ι) (tail : List Task) (prev : List Group) :
    ∃ gs, Stack.run children work root (2*ms.length+1) (task X tag s b ms xs :: tail,prev) =
      (tail,prev ++ gs) ∧ collect gs = represent X tag (Box.balanced X b s d ms xs) := by
  induction d generalizing ms xs tail prev with
  | zero =>
    have he : ms = [] := by simpa using hlen
    subst ms
    exact ⟨[([],[])],rfl,rfl⟩
  | succ d ih =>
    rw [Box.balanced]
    cases hd : ms.drop (ms.length/2) with
    | nil =>
      have he : ms = [] :=
        List.length_eq_zero_iff.mp (by have := List.drop_eq_nil_iff.mp hd; omega)
      subst ms
      exact ⟨[([],[])],rfl,rfl⟩
    | cons m rs =>
      let ls := ms.take (ms.length/2)
      let rem := xs.filter (fun i => !Box.active X m i)
      let mid := Box.cohort X b s (xs.filter (Box.active X m))
      let lo := rem.filter (Box.before X m)
      let hi := rem.filter (fun i => !Box.before X m i)
      have hl : ls.length = ms.length/2 := by simp [ls]; omega
      have hr := congrArg List.length hd
      rw [List.length_drop,List.length_cons] at hr
      rw [pow_succ] at hlen
      obtain ⟨u,hu,hu'⟩ := ih (ms := ls) (by omega) lo (task X tag s b rs hi :: tail)
        (prev ++ [represent X tag mid])
      obtain ⟨v,hv,hv'⟩ := ih (ms := rs) (by omega) hi tail ((prev ++ [represent X tag mid]) ++ u)
      refine ⟨[represent X tag mid] ++ (u ++ v),?_,?_⟩
      · rw [Stack.run_cons,children_task X tag s xs hd,work_task X tag s hb xs hd,
          show 2*ms.length = (2*ls.length+1)+(2*rs.length+1) by omega,Stack.run_add]
        change Stack.run children work root _ (Stack.run children work root _
          (task X tag s b ls lo :: task X tag s b rs hi :: tail,prev ++ [represent X tag mid])) = _
        rw [hu,hv,List.append_assoc,List.append_assoc]
      · apply collect_join X tag _ (collect_join X tag hu' hv')
        simp [collect,represent,mid]

theorem execute_spec (hb : 0 < b) (d : ℕ) {ms : List ℚ} (hlen : ms.length < 2 ^ d)
    (xs : List ι) : execute (task X tag s b ms xs) =
      represent X tag (Box.balanced X b s d ms xs) := by
  obtain ⟨gs,hg,h⟩ := traversal X tag s hb (task X tag s b ms xs) d hlen xs [] []
  unfold execute Stack.visit
  rw [show count (task X tag s b ms xs) = 2*ms.length+1 from rfl,hg]
  exact h

end DSA.Machine.Boxing.Median
