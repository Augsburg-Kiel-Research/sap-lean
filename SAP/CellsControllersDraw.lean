/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsControllersMenu

@[expose] public section

/-!
# Encoding a comparison as a slot path

The comparison fixes the records used by each task. At most one
controller occupies either side at a given slot. The resulting list
of frames is a walk in the very same sweep used by the algorithm.
-/
namespace SAP.Mixed.Controls
open Cells
open Quantitative.Path.Sweep (Here)

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)
    (owns : Bool → ι → Prop) (code : ι → K) (f : Fin m → Frame K)

def Drawn := ∀ t d j, j ∈ f t d ↔
    ∃ i, owns d i ∧ Here T i t.val ∧ code i = j

def path := (List.finRange m).map fun t => (t,f t)

theorem mem_path (x : Arc K m) : x ∈ path f ↔ x.2 = f x.1 := by
  obtain ⟨t,u⟩ := x
  simp [path,eq_comm]

theorem path_time : (path f).map Prod.fst = List.finRange m := by rw [path,List.map_map]; exact List.map_id _

theorem draw (hu : ∀ d i j, owns d i → owns d j → X.Meet i j → i = j) :
    ∃ f, Drawn T owns code f := by
  classical
  have hh (t : Fin m) (d : Bool) : ∃ o : Option K,
      ∀ j, j ∈ o ↔ ∃ i, owns d i ∧ Here T i t.val ∧ code i = j := by
    by_cases h : ∃ i, owns d i ∧ Here T i t.val
    · obtain ⟨i,hi,ht⟩ := h
      refine ⟨some (code i),?_⟩
      intro j
      constructor
      · intro hj
        exact ⟨i,hi,ht,Option.some.inj hj⟩
      · rintro ⟨k,hk,hk',rfl⟩
        rw [hu d k i hk hi (hk'.meet ht)]
        rfl
    · exact ⟨none,fun j => ⟨fun h => by contradiction,
        fun ⟨i,hi,ht,_⟩ => False.elim (h ⟨i,hi,ht⟩)⟩⟩
  choose f hf using hh
  exact ⟨f,hf⟩

variable {T C owns code f}

theorem Drawn.get (h : Drawn T owns code f) {i : ι} {t : Fin m} {d : Bool}
    (hi : owns d i) (ha : Here T i t.val) : code i ∈ f t d :=
  (h t _ _).mpr ⟨i,hi,ha,rfl⟩

theorem Drawn.chain (h : Drawn T owns code f) (hc : ∀ i, C.label (code i) = i) :
    (path f).IsChain (fun x y => C.right T x = C.left T y) := by
  rw [path,List.isChain_map,List.isChain_iff_getElem]
  intro i hi
  rw [List.getElem_finRange,List.getElem_finRange]
  generalize he : Fin.cast _ (⟨i,_⟩ : Fin (List.finRange m).length) = t
  generalize he' : Fin.cast _ (⟨i+1,hi⟩ : Fin (List.finRange m).length) = u
  have hh : u.val = t.val+1 := by rw [← he',← he]; rfl
  refine Prod.ext (Fin.ext hh.symm) ?_
  funext d
  apply Option.ext
  intro j
  rw [← Option.mem_def,← Option.mem_def,C.right_mem T,C.left_mem T]
  change j ∈ f t d ∧ t.val < T.last (C.label j) ↔
    j ∈ f u d ∧ T.first (C.label j) < u.val
  rw [h,h]
  constructor
  · rintro ⟨⟨k,hk,⟨hl,hu⟩,rfl⟩,ht⟩
    rw [hc] at ht ⊢
    exact ⟨⟨k,hk,⟨by omega,by omega⟩,rfl⟩,by omega⟩
  · rintro ⟨⟨k,hk,⟨hl,hu⟩,rfl⟩,ht⟩
    rw [hc] at ht ⊢
    exact ⟨⟨k,hk,⟨by omega,by omega⟩,rfl⟩,by omega⟩

variable [DecidableEq ι] [DecidableEq K] [Fintype ι]

theorem Drawn.walk (h : Drawn T owns code f) (hc : ∀ i, C.label (code i) = i)
    (hg : ∀ t, C.Good T (t,f t)) : ∃ s, (C.sweep T).walk s (path f) := by
  have hh := h.chain hc
  have hb (x) (hx : x ∈ path f) : C.Good T x := by
    obtain ⟨t,u⟩ := x
    obtain rfl : u = f t := (mem_path _ _).mp hx
    exact hg _
  generalize path f = xs at hh hb ⊢
  induction xs with
  | nil => exact ⟨initial _ _,trivial⟩
  | cons x xs ih =>
    refine ⟨C.left T x,(C.walk_cons T).mpr ⟨rfl,hb _ List.mem_cons_self,?_⟩⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      obtain ⟨he,hc⟩ := List.isChain_cons_cons.mp hh
      obtain ⟨s,hs⟩ := ih hc (fun _ hx => hb _ (List.mem_cons_of_mem _ hx))
      rw [he,((C.walk_cons T).mp hs).1]
      exact hs

omit [DecidableEq K] in
theorem Drawn.chosen (h : Drawn T owns code f) (hc : ∀ i, C.label (code i) = i) {i : ι} :
    i ∈ (C.explicit (path f)).tasks ↔ ∃ d, owns d i := by
  rw [C.mem_explicit]
  constructor
  · rintro ⟨x,hx,d,j,hj,h'⟩
    rw [(mem_path _ _).mp hx] at hj
    obtain ⟨l,hl,_,rfl⟩ := (h _ _ _).mp hj
    rw [hc] at h'
    exact ⟨d,h' ▸ hl⟩
  · rintro ⟨d,hd⟩
    let t : Fin m := ⟨T.first i,(T.length i).trans_lt (T.ends _)⟩
    exact ⟨(t,f t),(mem_path _ _).mpr rfl,d,code i,h.get hd ⟨le_rfl,T.length _⟩,hc _⟩

end SAP.Mixed.Controls
