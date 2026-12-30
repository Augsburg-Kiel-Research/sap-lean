/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineTrace

@[expose] public section

/-!
# Dispatching nonempty gaps in input order
-/

namespace DSA.Machine.Boxing.Outer
open DSA.Box.Algorithm

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b s R : ℕ} {ms : List ℚ}
    {as xs : List ι} {c : ι → ℕ}

theorem gap_children (hm : ms ≠ []) (i : ι) (ys : List ι) :
    let zs := i::ys
    let p := fun j => decide (Box.key ms (X.start j) = Box.key ms (X.start i))
    children (ms,core X tag b s as zs c) =
      [([],core X tag b s as (zs.filter p) c),
       (ms,core X tag b s as (zs.filter fun j => !p j) c)] := by
  have hn := List.isEmpty_eq_false_iff.mpr hm
  simp only [children,core,call,List.map_cons,List.isEmpty_cons,hn,Bool.false_eq_true,
    ↓reduceIte,dispatch]
  simp only [← List.map_cons,List.filter_map,Function.comp_def]
  rfl

theorem gap_empty (hm : ms ≠ []) (xs : List ι) :
    work (ms,core X tag b s as xs c) = ([],[]) := by simp [work,hm]

variable [DecidableEq ι] {solve : List ι → Output ι}

theorem gap_traversal (hm : ms ≠ []) (hc : Box.Low X R as.toFinset c)
    (hd : ∀ i ∈ xs, i ∉ as.toFinset)
    (hk : ∀ i ∈ xs, ∀ t, X.Active i t → Box.key ms t = Box.key ms (X.start i))
    (hsolve : ∀ (k : List ℚ) (ys : List ι), ys ≠ [] → ys.Sublist xs →
      (∀ i ∈ ys, Box.key ms (X.start i) = k) →
      Works X b s R as.toFinset c ys (solve ys) ∧
        Trace ([],core X tag b s as ys c) (4*ys.length - 2) (answer X tag (solve ys))) :
    let v := gaps X as.toFinset c ms solve xs.length xs
    Works X b s R as.toFinset c xs v ∧
      Trace (ms,core X tag b s as xs c) (4*xs.length+1) (answer X tag v) := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ys.Sublist xs →
      let v := gaps X as.toFinset c ms solve n ys
      Works X b s R as.toFinset c ys v ∧
        Trace (ms,core X tag b s as ys c) (4*ys.length+1) (answer X tag v) from
    this xs.length xs le_rfl (List.Sublist.refl _)
  have leaf (n : ℕ) :
      Works X b s R as.toFinset c [] (gaps X as.toFinset c ms solve n []) ∧
      Trace (ms,core X tag b s as [] c) 1
        (answer X tag (gaps X as.toFinset c ms solve n [])) := by
    have hg : gaps X as.toFinset c ms solve n [] = empty c := by cases n <;> rfl
    rw [hg]
    refine ⟨empty_spec hc,?_⟩
    have h := Trace.leaf (q := (ms,core X tag b s as [] c)) rfl (le_refl 1)
    rw [gap_empty X tag hm] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro ys h _
    have he : ys = [] := by simpa using h
    rw [he]
    exact leaf _
  | succ n ih =>
    intro ys hlen hsub
    cases ys with
    | nil => exact leaf _
    | cons j ys =>
      let k := Box.key ms (X.start j)
      let p : ι → Bool := fun i => decide (Box.key ms (X.start i) = k)
      let yes := (j::ys).filter p
      let no := (j::ys).filter (fun i => !p i)
      have hj : j ∈ yes := List.mem_filter.mpr ⟨List.mem_cons_self ..,by simp [p,k]⟩
      obtain ⟨hyes,hy⟩ := hsolve k yes (List.ne_nil_of_mem hj)
        (List.filter_sublist.trans hsub) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
      have hp : (yes ++ no).Perm (j::ys) := List.filter_append_perm p _
      have hs := hp.length_eq
      rw [List.length_append] at hs
      have hypos := List.length_pos_of_mem hj
      obtain ⟨hno,hn⟩ := ih no (by omega) (List.filter_sublist.trans hsub)
      have separate (a : ι) (ha : a ∈ yes) (z : ι) (hz : z ∈ no) (h : X.Meet a z) : False := by
        obtain ⟨t,hat,hzt⟩ := X.meet_iff.mp h
        obtain ⟨ha',ha''⟩ := List.mem_filter.mp ha
        obtain ⟨hz',hz''⟩ := List.mem_filter.mp hz
        have he := (hk z (hsub.subset hz') t hzt).symm.trans (hk a (hsub.subset ha') t hat)
        have he' : p z = p a := by simp [p,he]
        simp [he',ha''] at hz''
      let d := gaps X as.toFinset c ms solve n no
      change Works X b s R as.toFinset c (j::ys) (sibling _ (solve yes) d) ∧
        Trace _ _ (answer X tag (sibling as.toFinset (solve yes) d))
      refine ⟨sibling_spec hyes hno hp separate,?_⟩
      rw [answer_sibling X tag hyes.1 hno.1
        (fun i hi => hd _ (hsub.subset (List.mem_filter.mp hi).1))
        (fun i hi hi' => separate i hi i hi' (X.meet_of_active (X.active_start i) (X.active_start i)))]
      exact Trace.two (gap_children X tag hm _ _) (gap_empty X tag hm _) hy hn (by omega)

end DSA.Machine.Boxing.Outer
