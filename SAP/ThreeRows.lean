/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.ThirdAlgorithm
public import SAP.CellsFirst
public import SAP.CellsSecond

@[expose] public section

/-! The three basic algorithms run on a common instance. At each cutoff
only the proof chooses a retained comparison. The programs do not use
the retained set or its addresses. -/
namespace SAP.Quantitative.Cutoff
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : Instance ι)
    (ids : List ι) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
    (g : Limits) (tag : ι ↪ Fin (Fintype.card ι)) (k : ℕ)

def three := firstOutputs X k ids hn all ++ secondOutputs X k ids hn all ++
  [thirdAnswer X k ids g tag]

theorem three_length : (three X ids hn all g tag k).length ≤ Fintype.card ι + n + 2 := by
  rw [three,List.length_append,List.length_append,second_length,List.length_singleton]
  have h := first_length X k ids hn all
  omega

theorem three_valid (a : Answer ι) (ha : a ∈ three X ids hn all g tag k) : X.Valid a := by
  rcases List.mem_append.mp ha with h|h
  · rcases List.mem_append.mp h with h|h
    · exact first_valid X k ids hn all _ h
    · exact second_valid X k ids hn all _ h
  · rw [List.mem_singleton.mp h]
    exact third_valid X k ids g tag

omit [Fintype ι] [DecidableEq ι] in
theorem extend {s : Finset ι} {xs ys : List (Answer ι)} {score : ℝ}
    (h : Covers X s xs score) (sub : ∀ a ∈ xs, a ∈ ys) : Covers X s ys score := by
  obtain ⟨a,ha,hv⟩ := h
  exact ⟨a,sub a ha,hv⟩

theorem three_scores {s : Finset ι} {y : ι → ℝ} (hy : X.Fits s y) (hp : 0 < X.value s)
    (hs : Retained X k s) (ht : Trimmed X k g s y) (hc : Cuts X k ids g tag) :
    let m := (classes X k s).mass hp
    let cover := Covers X s (three X ids hn all g tag k)
    cover m.A ∧ cover m.B ∧ cover m.C := by
  refine ⟨extend X (first_score X k ids hn all s hs ⟨y,hy⟩ hp) ?_,
    extend X (second_score X k ids hn all s hs ⟨y,hy⟩ hp) ?_,
    extend X (third_covered X k ids g tag all hc s y hy hp ht) ?_⟩
  · exact fun a h => List.mem_append_left _ (List.mem_append_left _ h)
  · exact fun a h => List.mem_append_left _ (List.mem_append_right _ h)
  · exact fun a h => List.mem_append_right _ h

theorem two {s : Finset ι} {y : ι → ℝ} (hy : X.Fits s y) (hp : 0 < X.value s)
    (hs : Retained X k s) (ht : Trimmed X k g s y) (hc : Cuts X k ids g tag) :
    ∃ score, 2 ≤ score ∧ Covers X s (three X ids hn all g tag k) score := by
  obtain ⟨a,b,c⟩ := three_scores X ids hn all g tag k hy hp hs ht hc
  by_contra! h
  let m := (classes X k s).mass hp
  have ha : m.A < 2 := lt_of_not_ge fun t => h _ t a
  have hb : m.B < 2 := lt_of_not_ge fun t => h _ t b
  have hc' : m.C < 2 := lt_of_not_ge fun t => h _ t c
  linarith only [m.sum,ha,hb,hc']

def basic := choose X (three X ids hn all g tag)

theorem basic_valid : X.Valid (basic X ids hn all g tag) :=
  choose_valid fun j _ => three_valid X ids hn all g tag j

end SAP.Quantitative.Cutoff
