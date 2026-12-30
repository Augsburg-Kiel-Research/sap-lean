/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJoint

@[expose] public section

/-! A frontier key suffices for both explicit and cell availability tests. -/
namespace SAP.Cells.Board
open DSA.Sweep Explicit
variable {ι : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    [DecidableEq ι]

omit [DecidableEq ι] in
theorem fresh {i : ι} {seen xs : List ι} (hs : seen.reverse ++ i::xs = B.T.ids.reverse) :
    i ∉ seen ∧ i ∉ xs ∧ (i::seen).Nodup := by
  have hn := List.nodup_reverse.mpr B.T.nodup
  rw [← hs] at hn
  obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp hn
  have hi : i ∉ seen := fun h =>
    hd i (List.mem_reverse.mpr h) i List.mem_cons_self rfl
  exact ⟨hi,(List.nodup_cons.mp hr).1,List.nodup_cons.mpr ⟨hi,List.nodup_reverse.mp hl⟩⟩

omit [DecidableEq ι] in
theorem agree {i : ι} {seen xs : List ι} {u v : ι → ℕ}
    (he : labels I seen (i::xs) u = labels I seen (i::xs) v)
    (j : ι) (hj : j ∈ seen) (hm : touches I.Meet j i) :
    u j = v j :=
  List.map_inj_left.mp he _ (mem_frontier.mpr ⟨hj,i,List.mem_cons_self,hm⟩)

theorem agree_next {i : ι} {seen xs : List ι} {u v : ι → ℕ}
    (he : labels I seen (i::xs) u = labels I seen (i::xs) v) (n : ℕ) :
    labels I (i::seen) xs (put u i n) = labels I (i::seen) xs (put v i n) := by
  apply List.map_congr_left
  intro j hj
  obtain ⟨ht,l,hl,hm⟩ := mem_frontier.mp hj
  by_cases h : j = i
  · simp [put,h]
  · have hs := (List.mem_cons.mp ht).resolve_left h
    have hu := List.map_inj_left.mp he j
      (mem_frontier.mpr ⟨hs,l,List.mem_cons_of_mem _ hl,hm⟩)
    simp [put,h,hu]

theorem labels_put {i : ι} {seen xs : List ι} {u v : ι → ℕ}
    (he : labels I seen (i::xs) u = labels I seen (i::xs) v) :
    labels I (i::seen) xs (put u i (v i)) = labels I (i::seen) xs v := by
  rw [agree_next he]
  exact congrArg (labels I (i::seen) xs) (by ext j; by_cases h : j = i <;> simp [put,h])

theorem transfer {i : ι} {seen xs : List ι} {u v : ι → ℕ}
    (hi : i ∉ seen) (hv : B.legal (i::seen) v)
    (hu : B.legal seen u) (he : labels I seen (i::xs) u = labels I seen (i::xs) v) :
    B.legal (i::seen) (put u i (v i)) :=
  (localTest I B.grid B.permit).replace hi hv hu (agree he)

theorem transfer_put {i : ι} {seen xs : List ι} {u v : ι → ℕ} (n : ℕ)
    (hi : i ∉ seen) (hv : B.legal (i::seen) (put v i n))
    (hu : B.legal seen u) (he : labels I seen (i::xs) u = labels I seen (i::xs) v) :
    B.legal (i::seen) (put u i n) := by
  have h := (localTest I B.grid B.permit).replace hi hv hu (fun j hj hm => by
    have hj' : j ≠ i := fun e => hi (e ▸ hj)
    simp only [put,hj',ite_false,agree he j hj hm])
  simpa only [legal,put,ite_true] using h

theorem baseline {u : ι → ℕ} (hu : B.legal B.T.ids u) :
    value I B.T.ids u ≤ I.value B.base.tasks := by
  rw [value,← score_eq I B.grid B.T.nodup]
  exact run_max _ _ _ B.T.nodup ((check_iff _ _ _).mp hu).allowed

theorem last_value {y : ι → ℕ} (hy : y ∈ B.row B.T.ids []) :
    I.value B.base.tasks ≤ value I B.T.ids y := by
  have ha := run_allowed I B.grid B.permit B.T.ids
  obtain ⟨z,hz,_,hv⟩ := Sweep.complete (pay I) (localTest I B.grid B.permit)
    B.T.nodup ((check_iff _ _ _).mpr ha.good) []
  have he : z = y := List.inj_on_of_nodup_map
    (Sweep.distinct (pay I) (touches I.Meet) (check I B.grid B.permit)
      B.grid.length B.T.ids []) hz hy (by simp [key,DSA.Sweep.frontier])
  rw [← he,base,← ha.tasks,score_eq I B.grid B.T.nodup]
  exact hv

theorem extend {i : ι} {seen xs : List ι}
    (hs : seen.reverse ++ i::xs = B.T.ids.reverse)
    (x : B.Vertex) (n : ℕ) (hz : B.legal (i::seen) (put x.val i n)) :
    ∃ a ∈ B.graph.edges i x, a.code = n := by
  have hids : xs.reverse ++ (i::seen) = B.T.ids := by
    simpa using congrArg List.reverse hs
  obtain ⟨y,hy,hkey,hval⟩ := Sweep.complete (pay I) (localTest I B.grid B.permit)
    (B.fresh hs).2.2 hz xs
  let t : B.Vertex := ⟨y,B.row_mem hids hy⟩
  have hb := (localTest I B.grid B.permit).bounded hz List.mem_cons_self
  refine ⟨⟨i,x,t,n⟩,(B.mem_edges hs).mpr ⟨rfl,rfl,?_,hz,?_,hkey,hval,?_⟩,rfl⟩
  · simpa [put] using hb
  · exact Sweep.sound (localTest I B.grid B.permit) hy
  · intro hn
    subst xs
    simp only [List.reverse_nil,List.nil_append] at hids
    rw [hids]
    apply B.last_value
    rw [← hids]
    exact hy

end SAP.Cells.Board
