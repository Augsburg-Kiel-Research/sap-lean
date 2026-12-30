/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeList

@[expose] public section

/-!
# Scans of finite families with dependent element types

The element supplied to a scan is represented by its record. Its index
in the mathematical family, and the proof of membership used by the
algorithm's specification, are unavailable to the machine.
-/
namespace SAP.Runtime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B]
    {I : Ω → Type} {e : Ω → R} {l : ∀ x, List (I x)} {a : ∀ x, I x → A}

structure Cursor (l : ∀ x, List (I x)) where
  w : Ω
  item : I w
  mem : item ∈ l w

def read (l : ∀ x, List (I x)) (e : Ω → R) (a : ∀ x, I x → A)
    (u : Cursor l) : R × A := (e u.w,a u.w u.item)

abbrev Scan (e : Ω → R) (l : ∀ x, List (I x)) (a : ∀ x, I x → A) :=
  Runs e (fun x => (l x).map (a x))

namespace Runs

theorem records {xs : Ω → List A} (h : Runs e xs) :
    Scan e xs (fun _ i => i) :=
  h.congr fun x => (List.map_id (xs x)).symm

theorem capture {g : Ω → B} (h : Runs e g) :
    Runs (read l e a) (fun u => g u.w) :=
  h.lift Cursor.w (fun u => a u.w u.item)

theorem item (l : ∀ x, List (I x)) (e : Ω → R) (a : ∀ x, I x → A) :
    Runs (read l e a) (fun u => a u.w u.item) :=
  (input _).snd

end Runs

namespace Scan

theorem count (h : Scan e l a) : Runs e (fun x => (l x).length) :=
  (Runs.count h).congr fun _ => List.length_map _

theorem reverse (h : Scan e l a) : Scan e (fun x => (l x).reverse) a :=
  (Runs.reverse h).congr fun _ => List.map_reverse.symm

theorem append (h : Scan e l a) {m : ∀ x, List (I x)} (k : Scan e m a) :
    Scan e (fun x => l x ++ m x) a :=
  (Runs.append h k).congr fun _ => List.map_append.symm

theorem map (h : Scan e l a) (f : ∀ x, I x → B)
    (k : Runs (read l e a) (fun u => f u.w u.item)) : Scan e l f := by
  obtain ⟨L,hL,hls⟩ := h
  obtain ⟨F,hF,hfs⟩ := k
  refine ⟨_,mapWith hF .id' hL,fun x => ?_⟩
  rw [hls,List.map_map]
  exact List.map_congr_left fun i hi => hfs ⟨x,i,hi⟩

theorem flatMap (h : Scan e l a) (f : ∀ x, I x → List B)
    (k : Runs (read l e a) (fun u => f u.w u.item)) :
    Runs e (fun x => (l x).flatMap (f x)) :=
  (Runs.join (map h f k)).congr fun _ => by rw [List.flatMap_def]

theorem filter (h : Scan e l a) (p : ∀ x, I x → Bool)
    (k : Runs (read l e a) (fun u => p u.w u.item)) :
    Scan e (fun x => (l x).filter (p x)) a := by
  obtain ⟨L,hL,hls⟩ := h
  obtain ⟨F,hF,hfs⟩ := k
  refine ⟨_,filterWith hF .id' hL,fun x => ?_⟩
  rw [hls,List.filter_map]
  exact congrArg (List.map (a x)) (List.filter_congr fun i hi => hfs ⟨x,i,hi⟩)

theorem all (h : Scan e l a) (p : ∀ x, I x → Bool)
    (k : Runs (read l e a) (fun u => p u.w u.item)) :
    Runs e (fun x => (l x).all (p x)) := by
  obtain ⟨L,hL,hls⟩ := h
  obtain ⟨F,hF,hfs⟩ := k
  refine ⟨_,allWith hF .id' hL,fun x => ?_⟩
  rw [hls]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.forall_mem_map]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [← show F (e x,a x i) = p x i from hfs ⟨x,i,hi⟩]

theorem forallMem (h : Scan e l a) (p : ∀ x, I x → Prop) [∀ x, DecidablePred (p x)]
    (k : Runs (read l e a) (fun u => decide (p u.w u.item))) :
    Runs e (fun x => decide (∀ i ∈ l x, p x i)) := by
  apply (all h (fun x i => decide (p x i)) k).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem sort (h : Scan e l a) (f : ∀ x, I x → ℚ)
    (k : Runs (read l e a) (fun u => f u.w u.item)) :
    Scan e (fun x => (l x).mergeSort fun i j => decide (f x i ≤ f x j)) a := by
  obtain ⟨L,hL,hls⟩ := h
  obtain ⟨F,hF,hfs⟩ := k
  have hs := mergeSortWithInput (r := fun r i j => F (r,i) ≤ F (r,j)) hL
    (rat_le' (hF.comp (fst _ _)) (hF.comp ((fst _ _).fst'.prod (snd _ _))))
    (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
  refine ⟨_,hs,fun x => ?_⟩
  rw [hls]
  symm
  apply List.map_mergeSort
  intro i hi j hj
  rw [show F (e x,a x i) = f x i from hfs ⟨x,i,hi⟩,
    show F (e x,a x j) = f x j from hfs ⟨x,j,hj⟩]

end Scan
end SAP.Runtime
