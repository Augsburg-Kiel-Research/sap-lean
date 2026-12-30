/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsLevelsBody

@[expose] public section

/-!
# Reconstructing one table entry

The extra reward paid on each private chain equals the actual value
of its stored assignments. Retain all of these and then add the current
palette's assignments, preserving the original edge path.
-/
namespace SAP.Cells.Levels
open Finset

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (P : Sweep ι σ E m) (L : Level T E) (ls : List (Level T E))
    (as : List (Entry ι σ E))

def rows (X : Instance ι) (as : List (Entry ι σ E)) (j : Fin as.length) :=
  (as.get j).row X

variable [DecidableEq ι]

def collect : List (Fin as.length) → Answer ι
  | [] => Instance.skip
  | j::js => join (as.get j).body (collect js)

variable [DecidableEq σ] [DecidableEq E]

abbrev Local (s t : σ) (es : List E) (js : List (Fin as.length)) :=
  Chains.Decomp (L.program P s t) L.keep (rows X as) s es js

omit [DecidableEq E] in
theorem reconstruct (hs : ∀ a ∈ as, Sound P ls a) {s t u : σ} {es : List E}
    {js : List (Fin as.length)} (hd : Chains.Decomp (L.program P s t) L.keep (rows X as) u es js)
    (ht : (es.map P.time).Nodup) :
    Body P ls es (collect as js) ∧ Ranks (L::ls) es ∧
    X.value (collect as js).tasks = Chains.credit (rows X as) js := by
  induction hd with
  | nil _ =>
    exact ⟨Body.empty _ _ _,by simp [Ranks],by simp [collect,Instance.skip,Instance.value,Chains.credit]⟩
  | @solo s e es js _ he _ ih =>
    obtain ⟨hb,hr,hv⟩ := ih (List.nodup_cons.mp ht).2
    refine ⟨hb.extend ht (fun _ hx => List.mem_cons_of_mem _ hx),?_,hv⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ⟨L,List.mem_cons_self,he⟩
    · exact hr f hf
  | @row s j es js _ _ _ ih =>
    have hj := hs (as.get j) (List.get_mem _ _)
    change ((as.get j).steps ++ es).map P.time |>.Nodup at ht
    have hu := ht
    rw [List.map_append] at hu
    obtain ⟨hb,hr,hv⟩ := ih (List.nodup_append.mp hu).2.1
    obtain ⟨ha,he⟩ := hj.body.append hb ht
    refine ⟨ha,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with h|h
      · obtain ⟨l,hl,hk⟩ := hj.ranks _ h
        exact ⟨l,List.mem_cons_of_mem _ hl,hk⟩
      · exact hr _ h
    · rw [collect,he,hv,Chains.credit,Chains.credit,List.map_cons,List.sum_cons]
      rfl

variable [Fintype ι]

def current (b : Chains.Result ι E L.k as.length) : Answer ι :=
  ⟨assigned b.cell,b.addr⟩

def assemble (s : σ) (b : Chains.Result ι E L.k as.length) : Entry ι σ E :=
  ⟨s,b.route,join (collect as b.rows) (current L as b)⟩

omit [DecidableEq E] [DecidableEq ι] in
theorem current_body {s t : σ} {ts : List (Fin m)} {b : Chains.Result ι E L.k as.length}
    (hv : Chains.Valid (L.program P s t) L.keep (rows X as) L.board ts b) :
    Body P [L] b.route (current L as b) := by
  have he : b.route.map P.time = ts := hv.time
  refine ⟨hv.fits,?_,?_⟩
  · intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    rw [he]
    exact (hv.allow _ _ hc).1
  · intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff _ _).mp hi
    exact ⟨L,List.mem_cons_self,c,(hv.allow _ _ hc).2,hv.bounds _ _ hc⟩

omit [DecidableEq E] in
theorem assemble_spec (ha : ∀ a ∈ as, Sound P ls a) (hc : Compatible P L ls)
    {s t : σ} {ts : List (Fin m)} (ht : ts <:+: List.finRange m)
    {b : Chains.Result ι E L.k as.length}
    (hv : Chains.Valid (L.program P s t) L.keep (rows X as) L.board ts b) :
    Sound P (L::ls) (assemble L as s b) ∧ Matches P s t ts (assemble L as s b) ∧
    X.value (assemble L as s b).body.tasks =
      Chains.credit (rows X as) b.rows + X.value (assigned b.cell) := by
  have he : b.route.map P.time = ts := hv.time
  have hd : b.route.map P.time <:+: List.finRange m := he.symm ▸ ht
  have hn := hd.sublist.nodup (List.nodup_finRange _)
  obtain ⟨hb,hr,hv'⟩ := reconstruct P L ls as ha hv.chain hn
  obtain ⟨hf,hu⟩ := hb.promote (current_body P L as hv) hc
  have hw := (program_chain P L s t b.route).mp (Chains.Decomp.chain _ _ _ hv.chain (by
    intro j _
    exact (program_walk P L s t _ _).mpr (ha _ (List.get_mem as j)).path))
  rw [hv'] at hu
  exact ⟨⟨hd,hw.1,hr,hf⟩,⟨rfl,he,hw.2⟩,hu⟩

end SAP.Cells.Levels
