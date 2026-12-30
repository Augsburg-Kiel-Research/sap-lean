/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeRows

@[expose] public section

/-! # The task records represent the integer instance, including duplicate data -/

namespace SAP.Lower.Tape

def fields {ι : Type} (X : SAP.Instance ι) (i : ι) : Row :=
  (X.start i,X.stop i,X.height i,X.profit i)

def Presents {ι : Type} (X : SAP.Instance ι) (r : Output) :=
  r.1 = X.capacity ∧ ∃ js : List ι, js.Nodup ∧ (∀ i, i ∈ js) ∧ r.2 = js.map (fields X)

variable {n m P : ℕ}

def task (n m P : ℕ) : (k : Kind) → Fin (count n m P k) → Job n m P
  | .upper, _ => .upper
  | .lower, _ => .lower
  | .upperComplement, _ => .upperComplement
  | .lowerComplement, _ => .lowerComplement
  | .g, i => .g i
  | .h, i => .h i
  | .a, i => .a i
  | .bar, i => .bar i
  | .startGuard, i => .startGuard i
  | .endGuard, i => .endGuard i
  | .reward, i =>
    let p : Fin m × Fin 3 := finProdFinEquiv.symm i
    .reward p.1 p.2
  | .early, i => .early i
  | .late, i => .late i

def labels (n m P : ℕ) := kinds.flatMap (fun k => List.ofFn (task n m P k))

theorem task_onto (j : Job n m P) : ∃ k i, task n m P k i = j := by
  cases j with
  | upper => exact ⟨.upper,⟨0,by simp [count]⟩,rfl⟩
  | lower => exact ⟨.lower,⟨0,by simp [count]⟩,rfl⟩
  | upperComplement => exact ⟨.upperComplement,⟨0,by simp [count]⟩,rfl⟩
  | lowerComplement => exact ⟨.lowerComplement,⟨0,by simp [count]⟩,rfl⟩
  | g i => exact ⟨.g,i,rfl⟩
  | h i => exact ⟨.h,i,rfl⟩
  | a i => exact ⟨.a,i,rfl⟩
  | bar i => exact ⟨.bar,i,rfl⟩
  | startGuard i => exact ⟨.startGuard,i,rfl⟩
  | endGuard i => exact ⟨.endGuard,i,rfl⟩
  | reward i j => exact ⟨.reward,finProdFinEquiv (i,j),by simp [task]⟩
  | early i => exact ⟨.early,i,rfl⟩
  | late i => exact ⟨.late,i,rfl⟩

theorem labels_all (j : Job n m P) : j ∈ labels n m P := by
  obtain ⟨k,i,h⟩ := task_onto j
  exact List.mem_flatMap.mpr ⟨k,by cases k <;> simp [kinds],List.mem_ofFn.mpr ⟨i,h⟩⟩

theorem labels_nodup (n m P : ℕ) : (labels n m P).Nodup := by
  have he : (labels n m P).toFinset = Finset.univ := by ext; simp [labels_all]
  have hc : (labels n m P).toFinset.card = (labels n m P).length := by
    rw [he,Finset.card_univ,job_count,labels,List.length_flatMap]
    have hl (k : Kind) : (List.ofFn (task n m P k)).length = count n m P k := List.length_ofFn
    rw [show (fun k => (List.ofFn (task n m P k)).length) = count n m P from funext hl]
    simp [kinds,count]
    omega
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑(labels n m P) : Multiset (Job n m P)))).mp hc

theorem range_map {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

variable (G : Gadget n m P) {rs : List ℕ}

theorem task_spec (h : ∀ i : Fin n, rs.getD i.val 0 = G.rank (i.val+1))
    (k : Kind) (i : Fin (count n m P k)) :
    item k (n,m,P,G.D,rs) i.val = fields G.scaled (task n m P k i) := by
  cases k with
  | h => rw [item,h i];rfl
  | a => rw [item,h i];rfl
  | upperComplement | lowerComplement | startGuard | endGuard =>
    simp only [item,width_eq]
    rfl
  | _ => rfl

theorem presents (h : ∀ i : Fin n, rs.getD i.val 0 = G.rank (i.val+1)) :
    Presents G.scaled (output (n,m,P,G.D,rs)) := by
  refine ⟨?_,labels n m P,labels_nodup _ _ _,labels_all,?_⟩
  · simp only [output,cap,width_eq]
    rfl
  · simp only [output,labels,List.map_flatMap]
    refine List.flatMap_congr fun k _ => ?_
    rw [sectionRows,range_map,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => task_spec G h k i)

end SAP.Lower.Tape
