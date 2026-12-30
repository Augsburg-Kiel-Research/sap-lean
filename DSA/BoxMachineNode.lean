/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineDispatch

@[expose] public section

/-!
# Correctness of one outer node

On a valid call the median traversal partitions the hit labels. Hence
the length clip for arbitrary machine records is inactive. The inherited
table lists the new labels in input order with their computed colors.
-/

namespace DSA.Machine.Boxing.Outer
open DSA.Box.Algorithm

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b s d : ℕ} {ms : List ℚ}
    {as xs yes no : List ι} {c : ι → ℕ} {g : Box.Cohort ι} [DecidableEq ι]

theorem marks_core (j : ι) (ys : List ι) :
    marks (core X tag b s as (j::ys) c) = markers X as.toFinset (j::ys) (X.start j) :=
  eventMarks_eq X tag as (j::ys) c (X.start j)

omit [DecidableEq ι] in
theorem is_item (i : ι) (xs : List ι) : item X tag i ∈ xs.map (item X tag) ↔ i ∈ xs := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    exact (tag.injective (congrArg Prod.snd he)) ▸ hj
  · exact List.mem_map_of_mem

theorem node (hb : 0 < b) (hx : xs ≠ []) (hd : ∀ i ∈ xs, i ∉ as.toFinset)
    (he : marks (core X tag b s as xs c) = ms) (hms : ms.length < 2 ^ d)
    (hy : xs.filter (Box.hits X ms) = yes)
    (hn : xs.filter (fun i => !Box.hits X ms i) = no)
    (hge : Box.balanced X b s d ms yes = g) (hg : Box.Correct X b s yes g) :
    let c' := extend X as.toFinset c xs g.residual
    work ([],core X tag b s as xs c) = answer X tag (g,c') ∧
    ∃ vs : List ι, vs.toFinset = as.toFinset ∪ g.residual.toFinset ∧
      children ([],core X tag b s as xs c) = [(ms,core X tag b s vs no c')] := by
  let p := core X tag b s as xs c
  let c' := extend X as.toFinset c xs g.residual
  have split' : split (marks p) p.2.2 =
      (yes.map (item X tag),no.map (item X tag)) := by
    change split (marks (core X tag b s as xs c)) (xs.map (item X tag)) = _
    rw [he,split_eq X tag,hy,hn]
  have yes' : hit p = yes.map (item X tag) := congrArg Prod.fst split'
  have no' : unhit p = no.map (item X tag) := congrArg Prod.snd split'
  have med : median p = represent X tag g := by
    rw [median,yes']
    change Median.execute (Median.task X tag s b (marks p) yes) = _
    rw [show marks p = ms from he,Median.execute_spec X tag s hb d hms,hge]
  have hr : residue p = g.residual.map (item X tag) := by
    rw [residue,med,yes']
    apply List.take_of_length_le
    simp only [represent,List.length_map]
    have h := hg.perm.length_eq
    rw [List.length_append] at h
    omega
  have tr : records X tag g.residual
      (color X ((used X as.toFinset xs).image c) g.residual) (table p) := by
    rw [table,hr,← forbidden_eq X tag as xs c]
    exact draw_spec _ _ _ _
  have color' (i : ι) (hi : i ∈ g.residual) : read (table p) (item X tag i) = c' i := by
    rw [read_spec tr hi]
    simp [c',extend,hi]
  have align' (l : List ι) (hl : ∀ i ∈ l, i ∈ g.residual) :
      align (table p) (l.map (item X tag)) = l.map (fun i => (item X tag i,c' i)) := by
    rw [align,List.map_map]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,color' i (hl i hi)]
  have old (i : ι) (hi : i ∈ as) : c i = c' i := by
    have h : i ∉ g.residual := fun hm =>
      hd i (List.mem_filter.mp (hy.symm ▸ hg.residual_mem hm)).1 (List.mem_toFinset.mpr hi)
    simp [c',extend,h]
  let keep := yes.filter (fun i => decide (i ∈ g.residual))
  have hk : ∀ i ∈ keep, i ∈ g.residual :=
    fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hv : inherited p = (as ++ keep).map (fun i => (item X tag i,c' i)) := by
    rw [inherited,yes',hr,List.filter_map]
    dsimp only [Function.comp_def]
    simp only [is_item X tag]
    rw [align' keep hk,List.map_append]
    apply congrArg (· ++ _)
    change as.map (fun i => (item X tag i,c i)) = _
    exact List.map_congr_left (fun i hi => by rw [old i hi])
  constructor
  · change (align (table p) (residue p),(median p).2) = _
    rw [hr,align' _ (fun _ => id),med]
    rfl
  · refine ⟨as ++ keep,?_,?_⟩
    · have hset : keep.toFinset = g.residual.toFinset := by
        ext i
        simp only [List.mem_toFinset]
        exact ⟨hk i,fun hi => List.mem_filter.mpr ⟨hg.residual_mem hi,decide_eq_true hi⟩⟩
      rw [List.toFinset_append,hset]
    · have hne : p.2.2.isEmpty = false := by simp [p,core,call,hx]
      change children ([],p) = _
      simp only [children,hne,List.isEmpty_nil,Bool.false_eq_true,↓reduceIte,branch,hv,no',
        show marks p = ms from he]
      rfl

end DSA.Machine.Boxing.Outer
