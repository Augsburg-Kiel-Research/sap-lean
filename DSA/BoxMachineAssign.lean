/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineNode

@[expose] public section

/-!
# Polynomial-time machine for the marked-slot recursion

On a nonempty call with n requests the trace consumes at most 4n−2
iterations. There is one extra gap-dispatch operation per child, and
the requests hitting a mark stay out of both children.
-/

namespace DSA.Machine.Boxing.Outer
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Algorithm

def assign (p : StripInput) : Answer :=
  if p.2.isEmpty then ([],[]) else execute ([],p.1,[],p.2)

theorem assign_time : ComputableInPolyTime assign (batchCode itemCode) resultCode := by
  have hx := snd paramsCode (encList itemCode)
  exact ((listIsEmpty (encA := itemCode)).comp hx).ite (const ([],[]))
    (execute_time.comp ((const []).prod ((fst _ _).prod ((const []).prod hx))))

variable {ι : Type} [DecidableEq ι] {X : Instance ι} (tag : ι ↪ ℕ) {b s R : ℕ}
    {as xs : List ι} {c : ι → ℕ}

theorem traversal (hb : 0 < b) (hs : 0 < s) (hR : R = Box.budget (b*s*s)) (n : ℕ)
    (hlen : xs.length ≤ n) (hx : xs ≠ []) (hc : Box.Low X R as.toFinset c)
    (hd : ∀ i ∈ xs, i ∉ as.toFinset)
    (hv : (Box.changing X as.toFinset (support X xs)).card ≤ 2*R) :
    Trace ([],core X tag b s as xs c) (4*xs.length-2)
      (answer X tag (Box.Algorithm.run X b s n as.toFinset c xs)) := by
  induction n generalizing xs as c with
  | zero => exact (hx (by simpa using hlen)).elim
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons j ys =>
      let xs := j::ys
      let A := as.toFinset
      let D := support X xs
      let ms := markers X A xs (X.start j)
      have hms : ms = Box.marks X D A (X.start j) := markers_eq _ _ _ _
      let p := Box.hits X ms
      let yes := xs.filter p
      let rest := xs.filter fun i => !p i
      have hm : ms.length < 2 ^ Box.levels (b*s*s) := by
        have ha := Box.marks_length (X.start j) hv
        rw [hR] at ha
        rw [hms]
        exact ha.trans_lt (Box.marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
      have hh : Box.Hit X ms yes := fun i hi => Box.hits_iff.mp (List.mem_filter.mp hi).2
      let g := Box.balanced X b s (Box.levels (b*s*s)) ms yes
      have hgood : Box.Correct X b s yes g ∧ Box.Peak X R g.residual := by
        rw [hR]
        exact Box.balanced_correct hb hs _ (hms ▸ Box.marks_sorted _ _ _ _) hm hh
      obtain ⟨hg,hpeak⟩ := hgood
      let B := g.residual.toFinset
      have hB (i : ι) (hi : i ∈ B) : i ∈ yes := hg.residual_mem (List.mem_toFinset.mp hi)
      let c' := extend X A c xs g.residual
      have hext := extend_spec hc hd (fun i hi => (List.mem_filter.mp (hg.residual_mem hi)).1)
        hv hpeak
      have hkey (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) :
          Box.key ms t = Box.key ms (X.start i) := by
        apply Box.avoid_key _ ha
        intro m hmem hac
        have hey : p i = true := Box.hits_iff.mpr ⟨m,hmem,hac⟩
        have hno := (List.mem_filter.mp hi).2
        simp [hey] at hno
      have hpm : X.start j ∈ ms := by rw [hms]; exact Box.marks_progress _ _ _ _
      have hsml : rest.length < (j::ys).length := Box.shorter (i := j)
        (List.mem_cons_self ..) (Box.hits_iff.mpr ⟨X.start j,hpm,X.active_start j⟩)
      obtain ⟨hwork,vs,hvs,hchild⟩ := node X tag (c := c) (s := s) hb hx hd
        (marks_core X tag j ys) hm (yes := yes) rfl (no := rest) rfl rfl hg
      let solve := Box.Algorithm.run X b s n (A ∪ B) c'
      let v := gaps X (A ∪ B) c' ms solve rest.length rest
      have hset : vs.toFinset = A ∪ B := hvs
      have hcv : Box.Low X R vs.toFinset c' := hset.symm ▸ hext.1
      have hd' (i : ι) (hi : i ∈ rest) : i ∉ vs.toFinset := by
        rw [hset]
        intro hmem
        obtain ⟨hi',hno⟩ := List.mem_filter.mp hi
        rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hd i hi' hmem
        · have hey : p i = true := (List.mem_filter.mp (hB i hmem)).2
          simp [hey] at hno
      have hr : Works X b s R (A ∪ B) c' rest v ∧
          Trace (ms,core X tag b s vs rest c') (4*rest.length+1) (answer X tag v) := by
        unfold v
        rw [← hset]
        apply gap_traversal X tag (List.ne_nil_of_mem hpm) hcv hd' hkey
        intro k zs hn hy hk
        have hend : ∀ i ∈ Box.changing X A D, X.start i ∈ ms ∧ X.stop i ∈ ms := by
          rw [hms]
          exact Box.marks_endpoints _
        have hv' : (Box.changing X (A ∪ B) (Box.gap D ms k)).card ≤ 2*R :=
          Box.gap_bound k hend (fun i hi => hh i (hB i hi)) hpeak.here_le
        have hlen' := hy.length_le
        have hz : (Box.changing X vs.toFinset (support X zs)).card ≤ 2*R := by
          rw [hset]
          apply le_trans _ hv'
          apply Finset.card_le_card (restrict_changes _)
          intro i hi t ha
          have hi' := hy.subset hi
          exact ⟨⟨i,(List.mem_filter.mp hi').1,ha⟩,(hkey i hi' t ha).trans (hk i hi)⟩
        have hd'' (i : ι) (hi : i ∈ zs) := hd' i (hy.subset hi)
        unfold solve
        rw [← hset]
        exact ⟨run_spec hb hs hR n (by omega) hcv hd'' hz,ih (by omega) hn hcv hd'' hz⟩
      change Trace _ _ (answer X tag (g.join v.1,v.2))
      rw [answer_join X tag (g := g) (d := v) (c := c')
        (fun i hi => hr.1.2.2 i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))),← hwork]
      exact Trace.one hchild hr.2 (by omega)

theorem assign_spec (X : Instance ι) (hb : 0 < b) (hs : 0 < s) (xs : List ι) :
    assign ((b,s),xs.map (item X tag)) =
      answer X tag (Box.Algorithm.assign X b s xs) := by
  cases xs with
  | nil => rfl
  | cons j ys =>
    have h := traversal tag (X := X) (as := []) (c := fun _ => 0) hb hs rfl
      (j::ys).length le_rfl (List.cons_ne_nil _ _) ⟨by simp,by simp⟩ (by simp)
      (by simp [Box.changing,Box.touching])
    exact h.execute_eq (by simp [count,core,call]; omega)

end DSA.Machine.Boxing.Outer
