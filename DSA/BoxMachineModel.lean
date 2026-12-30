/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineDigits

@[expose] public section

/-!
# Relating stored colors to the recursive placement

Fresh jobs enter with zero internal offset. A carry prepends the
color of the child group containing the queried job. The width
doubles so that all remaining digits retain their previous value.
-/

namespace DSA.Machine.Boxing.Layers
open DSA.Box DSA.Box.Algorithm

variable {ι : Type} {X : Instance ι} {tag : ι ↪ ℕ} {u : ℚ} {i : ι} {v : Trays ι}
    {xs ys : List ι} {z : State} {N M b s : ℕ}

structure Model (X : Instance ι) (tag : ι ↪ ℕ) (i : ι) (u : ℚ) (v : Trays ι)
    (N M : ℕ) (z : State) : Prop where
  groups : z.1 = encode X tag v.groups
  address : ∀ l ∈ v.groups, i ∈ l → v.offset l i = u * value z.2 / 2
  fresh : i ∉ v.groups.flatten → z.2 = []
  digits : z.2.length ≤ M
  small : ∀ d ∈ z.2, d ≤ N

def addNew (z : State) (js : List Item) : State :=
  (z.1 ++ js.map (fun j => [j]),z.2)

variable [DecidableEq ι]

theorem Model.add (h : Model X tag i u v N M z) (hg : Good X u ys v)
    (hn : (ys ++ xs).Nodup) :
    Model X tag i u (join v (sing xs)) N M (addNew z (xs.map (item X tag))) := by
  refine ⟨?_,?_,?_,h.digits,h.small⟩
  · simp [addNew,h.groups,encode,join,sing,singles]
  · intro l hl hi
    change (if l ∈ v.groups then v.offset l else (sing xs).offset l) i = u * value z.2 / 2
    split
    · exact h.address _ (by assumption) hi
    · have hls : l ∈ singles xs := (List.mem_append.mp hl).resolve_left (by assumption)
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hls
      have he : i = j := List.mem_singleton.mp hi
      have ha : i ∉ v.groups.flatten := fun hm =>
        (List.nodup_append.mp hn).2.2 i (hg.perm.mem_iff.mp hm) j hj he
      simp [sing,h.fresh ha,value,valueFrom]
  · intro ha
    exact h.fresh (fun hm => ha (by simp [join,hm]))

theorem Model.advance (h : Model X tag i u v N M z) (hg : Good X u xs v)
    (hn : xs.Nodup) (hl : xs.length ≤ N) (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    Model X tag i (2*u) (lift X u b s v) N (M+1)
      (Layers.advance b s (item X tag i) z) := by
  let fs := Algorithm.unit (onHulls X) b s v.groups
  let out := fs.map List.flatten
  let sel := chosen fs (container out i)
  let r := hue (encode X tag sel) (item X tag i)
  have he : Layers.advance b s (item X tag i) z =
      (encode X tag out, if i ∈ out.flatten then r::z.2 else []) := by
    have hm : item X tag i ∈ (encode X tag out).flatten ↔ i ∈ out.flatten := by
      rw [encode,← List.map_flatten,mem_eq]
    rw [Layers.advance,h.groups,families_eq _ _ _ hb hs,record]
    dsimp only
    rw [flatten_eq,owner_eq,select_eq]
    simp only [out,fs] at hm
    simp only [hm]
    rfl
  change Model _ _ _ _ _ _ _ (Layers.advance _ _ _ _)
  rw [he]
  have hg' := (lift_spec hg hu hb hs).1
  have hp : fs.flatten.Perm v.groups := (Algorithm.unit_spec _ hb hs _).perm
  have hno : out.flatten.Nodup := hg'.perm.nodup_iff.mpr hn
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro l hmem hi
    have hit : i ∈ out.flatten := List.mem_flatten.mpr ⟨l,hmem,hi⟩
    obtain ⟨hc,hic⟩ := container_spec out i hit
    have heq : l = container out i := unique_group hno hmem hi hc hic
    subst l
    have hsel : sel ∈ fs ∧ sel.flatten = container out i := chosen_spec hc
    have hin : i ∈ sel.flatten := hsel.2.symm ▸ hic
    have hbox : container sel i ∈ v.groups := hp.mem_iff.mp (List.mem_flatten.mpr
      ⟨sel,hsel.1,(container_spec sel i hin).1⟩)
    have hr : r = color (onHulls X) ∅ sel (container sel i) := hue_eq X tag sel i hin
    change (color (onHulls X) ∅ sel (container sel i) : ℚ) * u +
      v.offset (container sel i) i =
        2*u * value (if i ∈ out.flatten then r::z.2 else []) / 2
    rw [ite_eq_left hit,value_cons,hr,h.address _ hbox (container_spec sel i hin).2]
    ring
  · exact fun ha => ite_eq_right (show i ∉ out.flatten from ha)
  · have := h.digits
    dsimp only
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  · intro d hd
    change d ∈ (if i ∈ out.flatten then r::z.2 else []) at hd
    split at hd
    · rename_i hit
      rcases List.mem_cons.mp hd with rfl | hd
      · have hsel : sel ∈ fs := (chosen_spec (container_spec out i hit).1).1
        have hlen := (List.sublist_flatten_of_mem hsel).length_le
        have hr : r ≤ sel.length := by simpa [encode,r] using hue_le (encode X tag sel) (item X tag i)
        exact hr.trans (hlen.trans (hp.length_eq.le.trans (hg.cover.length_le.trans hl)))
      · exact h.small _ hd
    · contradiction

end DSA.Machine.Boxing.Layers
