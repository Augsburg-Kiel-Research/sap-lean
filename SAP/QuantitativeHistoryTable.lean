/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeHistoryCut

@[expose] public section

/-!
# The near-origin table

A table entry is indexed by the last endpoint, the time path state
there and at most `k` previously placed labels. A transition places
one more body, optimizing both its span and the preceding gap.
-/
namespace SAP.Quantitative.Trim.History
open Finset
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]
    (H : History ι σ W)

def keys := H.grid.flatMap fun v => H.D.states.flatMap fun c =>
  (Tile.guesses (ι := ι) H.k).map (fun s => Key.mk v c s)

abbrev Rows (ι σ W : Type) := List (Key ι σ × Piece ι W)

def move (p : Key ι σ) (i : ι) (v : ℚ) (b c : σ) (xs : Rows ι σ W) :=
  if H.ready p i v b c then
    (H.D.options p.atY (v-H.X.height i) p.mark b).flatMap fun x =>
    (H.D.options (v-H.X.height i) v b c).flatMap fun y =>
    (xs.filter fun q => decide (q.1 = H.next p i v c)).map fun q => H.add i v x y q.2
  else []

def more (p : Key ι σ) (xs : Rows ι σ W) :=
  (univ.sort (· ≤ ·) : List ι).flatMap fun i => H.grid.flatMap fun v =>
  H.D.states.flatMap fun b => H.D.states.flatMap fun c => H.move p i v b c xs

def stop (p : Key ι σ) : List (Piece ι W) :=
  (H.D.options p.atY H.roof p.mark H.final).map (fun x => ⟨x,⟨∅,fun _ => 0⟩⟩)

def options (p : Key ι σ) (xs : Rows ι σ W) := H.stop p ++ H.more p xs

def table : ℕ → Rows ι σ W
  | 0 => []
  | k+1 =>
    let prev := table k
    H.keys.filterMap fun p => ((H.options p prev).argmax (H.D.score H.X)).map (p,·)

omit [DecidableEq σ] in
theorem keys_size :
    H.keys.length = H.grid.length * (H.D.states.length * (Fintype.card ι+1)^H.k) := by
  simp only [keys,Tile.guesses,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,Dissection.subsets_length,length_sort,card_univ]

theorem table_size (k : ℕ) : (H.table (k+1)).length ≤ H.keys.length := by
  rw [table]
  exact List.length_filterMap_le _ _

variable {H} {p : Key ι σ} {w : Piece ι W} {xs : Rows ι σ W} {n : ℕ}

theorem mem_more : w ∈ H.more p xs ↔
    ∃ i v b c x y z, v ∈ H.grid ∧ H.ready p i v b c ∧
      x ∈ H.D.options p.atY (v-H.X.height i) p.mark b ∧
      y ∈ H.D.options (v-H.X.height i) v b c ∧ (H.next p i v c,z) ∈ xs ∧
      H.add i v x y z = w := by
  constructor
  · intro hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hm
    unfold move at hm
    split at hm
    next hr =>
      obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨q,z⟩,hq,he⟩ := List.mem_map.mp hm
      obtain ⟨hq,hp⟩ := List.mem_filter.mp hq
      have hh : q = H.next p i v c := of_decide_eq_true hp
      subst q
      exact ⟨i,v,b,c,x,y,z,hv,hr,hx,hy,hq,he⟩
    next => simp at hm
  · rintro ⟨i,v,b,c,x,y,z,hv,hr,hx,hy,hz,rfl⟩
    have hb := (H.D.last (H.D.valid hx)).1
    have hc := (H.D.last (H.D.valid hy)).1
    refine List.mem_flatMap.mpr ⟨i,(mem_sort _).mpr (mem_univ i),List.mem_flatMap.mpr
      ⟨v,hv,List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,?_⟩⟩⟩⟩
    rw [move,ite_eq_left hr]
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨hz,decide_eq_true rfl⟩,rfl⟩⟩⟩

end SAP.Quantitative.Trim.History
