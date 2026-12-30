/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineLift
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum

@[expose] public section

/-!
# Recording an address as a list of colors

A query for one job keeps one color per band. Only after processing all
the bands do we form the dyadic sum. This keeps intermediate lengths
independent of how rational arithmetic is implemented.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Digits := List ℕ
abbrev State := Cells × Digits
abbrev stateCode := encProd boxesCode (encList encUnary)

def valueFrom (ds : Digits) (n : ℕ) :=
  ((ds.zipIdx n).map (fun d => (d.1:ℚ)/2^d.2)).sum

def value (ds : Digits) := valueFrom ds 0

theorem valueFrom_succ (ds : Digits) (n : ℕ) :
    valueFrom ds (n+1) = valueFrom ds n / 2 := by
  induction ds generalizing n with
  | nil => simp [valueFrom]
  | cons d ds ih =>
    simp only [valueFrom,List.zipIdx_cons,List.map_cons,List.sum_cons,add_div,
      pow_succ] at *
    rw [ih n.succ]
    ring

theorem value_cons (r : ℕ) (ds : Digits) : value (r::ds) = r + value ds / 2 := by
  have he := valueFrom_succ ds 0
  simp only [value,valueFrom,List.zipIdx_cons,List.map_cons,List.sum_cons,pow_zero,div_one] at *
  rw [he]

theorem value_time : ComputableInPolyTime value (encList encUnary) encRat := by
  have hr := rat_natCast.comp (unary_to_binary.comp (fst encUnary encUnary))
  exact rat_sum.comp ((ComputableInPolyTime.map
    (rat_div' hr (rat_pow' (const 2) (snd _ _)))).comp (zipIdx encUnary))

def select (fs : List Cells) (l : List Item) :=
  (fs.filter fun gs => decide (gs.flatten = l)).headD []

def record (q : Item) (ds : Digits) (fs : List Cells) : State :=
  let out := fs.map List.flatten
  let chosen := select fs (owner out q)
  (out, if q ∈ out.flatten then hue chosen q :: ds else [])

def advance (b s : ℕ) (q : Item) (z : State) :=
  record q z.2 (families ((b,s),z.1))

theorem select_time : ComputableInPolyTime (fun p : List Cells × List Item => select p.1 p.2)
    (encProd (encList boxesCode) (encList itemCode)) boxesCode := by
  have he := decide_eq' ((flatten itemCode).comp (snd (encList itemCode) boxesCode)) (fst _ _)
  exact listHeadDWithInput (filterWith he (snd _ _) (fst _ _)) (const [])

abbrev recCode := encProd itemCode (encProd (encList encUnary) (encList boxesCode))

theorem record_time :
    ComputableInPolyTime (fun p : Item × Digits × List Cells => record p.1 p.2.1 p.2.2)
      recCode stateCode := by
  have h := id' (encIn := recCode)
  have ho := (ComputableInPolyTime.map (flatten itemCode)).comp h.snd'.snd'
  have hc := select_time.comp (h.snd'.snd'.prod (owner_time.comp (ho.prod h.fst')))
  have hr := hue_time.comp (hc.prod h.fst')
  exact ho.prod ((decide_mem ((flatten _).comp ho) h.fst').ite_decide
    ((cons encUnary).comp (hr.prod h.snd'.fst')) (const []))

abbrev advCode := encProd paramsCode (encProd itemCode stateCode)

theorem advance_time :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Item × State => advance p.1.1 p.1.2 p.2.1 p.2.2)
      advCode stateCode := by
  have h := id' (encIn := advCode)
  exact record_time.comp (h.snd'.fst'.prod (h.snd'.snd'.snd'.prod
    (families_time.comp (h.fst'.prod h.snd'.snd'.fst'))))

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)

def chosen (fs : List (List (List ι))) (l : List ι) :=
  Box.Algorithm.first (fun ls => decide (ls.flatten = l)) fs []

theorem select_eq (fs : List (List (List ι))) (l : List ι) :
    select (fs.map (encode X tag)) (l.map (item X tag)) = encode X tag (chosen fs l) := by
  have hinj := List.map_injective_iff.mpr (item_inj X tag)
  have he : (fun gs : Cells => decide (gs.flatten = l.map (item X tag))) ∘ encode X tag =
      (fun gs => decide (gs.flatten = l)) := by
    funext gs
    simp [encode,← List.map_flatten,hinj.eq_iff]
  rw [select,List.headD_eq_head?_getD,List.head?_filter,List.find?_map,he,
    chosen,Box.Algorithm.first]
  cases fs.find? (fun gs => decide (gs.flatten = l)) <;> rfl

theorem chosen_spec {fs : List (List (List ι))} {l : List ι}
    (hl : l ∈ fs.map List.flatten) :
    chosen fs l ∈ fs ∧ (chosen fs l).flatten = l := by
  obtain ⟨ls,hls,he⟩ := List.mem_map.mp hl
  have hs := Box.Algorithm.first_spec (xs := fs) (p := fun ls => decide (ls.flatten = l))
    [] ⟨ls,hls,decide_eq_true he⟩
  exact ⟨hs.1,of_decide_eq_true hs.2⟩

omit [DecidableEq ι] in
theorem flatten_eq (fs : List (List (List ι))) :
    (fs.map (encode X tag)).map List.flatten = encode X tag (fs.map List.flatten) := by
  simp only [List.map_map,encode]
  apply List.map_congr_left
  intro l _
  exact List.map_flatten.symm

omit [DecidableEq ι] in
theorem unique_group {gs : List (List ι)} (hn : gs.flatten.Nodup) {i : ι} {l r : List ι}
    (hl : l ∈ gs) (hi : i ∈ l) (hr : r ∈ gs) (hj : i ∈ r) : l = r := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [List.flatten_cons,List.nodup_append] at hn
    rcases List.mem_cons.mp hl with rfl | hl1 <;> rcases List.mem_cons.mp hr with rfl | hr1
    · rfl
    · exact (hn.2.2 i hi i (List.mem_flatten.mpr ⟨r,hr1,hj⟩) rfl).elim
    · exact (hn.2.2 i hj i (List.mem_flatten.mpr ⟨l,hl1,hi⟩) rfl).elim
    · exact ih hn.2.1 hl1 hr1

end DSA.Machine.Boxing.Layers
