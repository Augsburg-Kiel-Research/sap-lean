/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineCallTime

@[expose] public section

/-!
# Relating depth-first traces to the two outputs of a call
-/

namespace DSA.Machine.Boxing.Outer
open DSA.Box.Algorithm

def combine (a b : Answer) : Answer := (a.1 ++ b.1,a.2 ++ b.2)

theorem collect_add (a b : List Answer) : collect (a ++ b) = combine (collect a) (collect b) := by
  simp [collect,combine]

def Trace (q : Task) (limit : ℕ) (out : Answer) : Prop :=
  ∀ (root : Task) (tail : List Task) (prev : List Answer), ∃ k ≤ limit, ∃ l,
    Stack.run children work root k (q::tail,prev) = (tail,prev ++ l) ∧ collect l = out

variable {q a b : Task} {u v : Answer} {k i j : ℕ}

theorem Trace.leaf (h : children q = []) (hk : 1 ≤ k) : Trace q k (work q) := by
  intro root tail prev
  refine ⟨1,hk,[work q],?_,?_⟩
  · rw [Stack.run_cons,h]
    rfl
  · simp [collect]

theorem Trace.one (h : children q = [a]) (hu : Trace a i u) (hk : i+1 ≤ k) :
    Trace q k (combine (work q) u) := by
  intro root tail prev
  obtain ⟨n,hn,l,hl,he⟩ := hu root tail (prev ++ [work q])
  refine ⟨n+1,by omega,[work q] ++ l,?_,?_⟩
  · rw [Stack.run_cons,h,List.singleton_append,hl,List.append_assoc]
  · rw [collect_add,he]
    simp [collect]

theorem Trace.two (h : children q = [a,b]) (hw : work q = ([],[]))
    (hu : Trace a i u) (hv : Trace b j v) (hk : i+j+1 ≤ k) :
    Trace q k (combine u v) := by
  intro root tail prev
  obtain ⟨m,hm,l,hl,he⟩ := hu root (b::tail) (prev ++ [work q])
  obtain ⟨n,hn,r,hr,hf⟩ := hv root tail ((prev ++ [work q]) ++ l)
  refine ⟨m+n+1,by omega,[work q] ++ (l ++ r),?_,?_⟩
  · rw [Stack.run_cons,h,Stack.run_add,List.cons_append,List.singleton_append,hl,hr,
      List.append_assoc,List.append_assoc]
  · rw [collect_add,collect_add,he,hf,hw]
    simp [collect,combine]

theorem Trace.execute_eq (h : Trace q k u) (hk : k ≤ count q) : execute q = u := by
  obtain ⟨n,hn,l,hl,he⟩ := h q [] []
  unfold execute Stack.visit
  rw [← Nat.add_sub_of_le (hn.trans hk),Stack.run_add,hl,Stack.run_empty]
  exact he

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ)

def answer (o : Output ι) : Answer :=
  (o.1.residual.map (fun i => (item X tag i,o.2 i)),o.1.ordinary.map (List.map (item X tag)))

def core (b s : ℕ) (as xs : List ι) (c : ι → ℕ) : Core :=
  ((b,s),call X tag as xs c)

variable [DecidableEq ι] {r s : ℕ} {ys zs : List ι} {A : Finset ι}
    {f : ι → ℕ} {l d : Output ι}

theorem answer_sibling (hl : Box.Correct X r s ys l.1) (hd : Box.Correct X r s zs d.1)
    (ho : ∀ i ∈ zs, i ∉ A) (hn : ∀ i ∈ ys, i ∉ zs) :
    answer X tag (sibling A l d) = combine (answer X tag l) (answer X tag d) := by
  simp only [answer,sibling,Box.Cohort.join,List.map_append,combine]
  congr 1
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    have h : i ∈ A ∪ l.1.residual.toFinset :=
      Finset.mem_union_right _ (List.mem_toFinset.mpr hi)
    simp only [combineRows,h,↓reduceIte]
  · apply List.map_congr_left
    intro i hi
    have h : i ∉ A ∪ l.1.residual.toFinset := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ho _ (hd.residual_mem hi) hm
      · exact hn _ (hl.residual_mem (List.mem_toFinset.mp hm)) (hd.residual_mem hi)
    simp only [combineRows,h,↓reduceIte]

omit [DecidableEq ι] in
theorem answer_join {g : Box.Cohort ι} {c : ι → ℕ}
    (h : ∀ i ∈ g.residual, d.2 i = c i) :
    answer X tag (g.join d.1,d.2) = combine (answer X tag (g,c)) (answer X tag d) := by
  simp only [answer,Box.Cohort.join,List.map_append,combine]
  rw [List.map_congr_left (l := g.residual)
    (f := fun i => (item X tag i,d.2 i)) (g := fun i => (item X tag i,c i))
    (fun i hi => by rw [h i hi])]

end DSA.Machine.Boxing.Outer
