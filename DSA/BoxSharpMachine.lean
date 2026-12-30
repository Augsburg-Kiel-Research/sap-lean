/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachinePack

@[expose] public section

/-!
# Polynomial-time equal-height boxes and fixed addresses

The integer p is encoded in binary. The other inputs are the height
cap h and the tagged requests. The layout records every box by its
member list and stores an internal offset for each input identifier.
The final packing adds the address of the box to this offset.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Algorithm

abbrev SharpData := (ℕ × ℚ) × List Item

def sharpBoxes (d : SharpData) : Cells :=
  (combined (d.1,d.2.headD default,d.2)).1

def answers (f : Query → ℚ) (d : SharpData) :=
  d.2.map fun i => (i.2,f (d.1,i,d.2))

def sharpOffsets := answers (fun q => (combined q).2)

def sharpLayout (d : SharpData) := (sharpBoxes d,sharpOffsets d)

def sharpPack := answers address

theorem sharpBoxes_time : ComputableInPolyTime sharpBoxes listCode boxesCode := by
  have hp := fst argCode (encList itemCode)
  have hl := snd argCode (encList itemCode)
  have hi := listHeadDWithInput hl (const default)
  exact combined_time.fst'.comp (hp.prod (hi.prod hl))

theorem answers_time {f : Query → ℚ} (hf : ComputableInPolyTime f queryCode encRat) :
    ComputableInPolyTime (answers f) listCode (encList answerCode) := by
  have hp := fst listCode itemCode
  have hi := snd listCode itemCode
  have he := hf.comp (hp.fst'.prod (hi.prod hp.snd'))
  exact mapWith (hi.snd'.prod he) id' (snd _ _)

theorem sharpOffsets_time :
    ComputableInPolyTime sharpOffsets listCode (encList answerCode) :=
  answers_time combined_time.snd'

theorem sharpLayout_time :
    ComputableInPolyTime sharpLayout listCode (encProd boxesCode (encList answerCode)) :=
  sharpBoxes_time.prod sharpOffsets_time

theorem sharpPack_time : ComputableInPolyTime sharpPack listCode (encList answerCode) :=
  answers_time address_time

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)
    {p : ℕ} {h : ℚ} {xs : List ι}

theorem sharpBoxes_eq (hp : 2 ≤ p) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) :
    sharpBoxes ((p,h),xs.map (item X tag)) =
      encode X tag (Algorithm.pointwise X p h xs).groups := by
  cases xs with
  | nil => rfl
  | cons i ys =>
    exact (combined_spec tag i hp hh hn hx (n := (i::ys).length) le_rfl).groups

theorem sharpOffsets_lookup (hp : 2 ≤ p) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) {l : List ι}
    (hl : l ∈ (Algorithm.pointwise X p h xs).groups) {i : ι} (hi : i ∈ l) :
    (sharpOffsets ((p,h),xs.map (item X tag))).lookup (tag i) =
      some ((Algorithm.pointwise X p h xs).offset l i) := by
  have hm := combined_spec tag i hp hh hn hx (n := xs.length) le_rfl
  have hin := hm.good.perm.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hi⟩)
  let f := fun j => (combined ((p,h),item X tag j,xs.map (item X tag))).2
  rw [sharpOffsets,answers,List.map_map]
  exact (lookup_tagged tag f i hin).trans (congrArg some (hm.address l hl hi).symm)

theorem sharpLayout_spec (hp : 2 ≤ p) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) :
    let out := sharpLayout ((p,h),xs.map (item X tag))
    ∃ v : Trays ι, Good X (block p h) xs v ∧ out.1 = encode X tag v.groups ∧
      (∀ l ∈ v.groups, ∀ i ∈ l, out.2.lookup (tag i) = some (v.offset l i)) ∧
      ∀ t, charge X (block p h) v.groups t ≤ Sharp.rate p * amount X xs t + Sharp.error p h := by
  obtain ⟨hg,hc⟩ := Sharp.pointwise_bound hp hh hx
  exact ⟨_,hg,sharpBoxes_eq X tag hp hh hn hx,
    fun _ hl _ hi => sharpOffsets_lookup X tag hp hh hn hx hl hi,hc⟩

theorem sharpPack_eq (hp : 2 ≤ p) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) :
    sharpPack ((p,h),xs.map (item X tag)) =
      xs.map (fun i => (tag i,Sharp.pack X p h xs i)) := by
  rw [sharpPack,answers,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact congrArg (Prod.mk (tag i)) (address_sharp X tag hp hh hn hx i hi)

theorem sharpPack_spec {L : ℚ} (hp : 2 ≤ p) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) (hl : ∀ t, amount X xs t ≤ L) :
    ∃ y : ι → ℚ, sharpPack ((p,h),xs.map (item X tag)) = xs.map (fun i => (tag i,y i)) ∧
      Inside X (Sharp.rate p * L + Sharp.error p h) xs y :=
  ⟨_,sharpPack_eq X tag hp hh hn hx,Sharp.pack_bound hp hh hx hl⟩

end DSA.Machine.Boxing.Layers
