/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineColumn

@[expose] public section

/-!
# Correctness of one guarded carry

Every group contains a source job and every stored record is from
the source list. Each color is at most the number of source jobs.
Consequently the length guard always succeeds on valid calls.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Algorithm

variable {ι : Type} {X : Instance ι} {tag : ι ↪ ℕ} {p k n b M : ℕ} {h u r : ℚ}
    {i : ι} {us xs ys now later : List ι} {v : Trays ι} {z : State}

def problem (X : Instance ι) (tag : ι ↪ ℕ) (p : ℕ) (h : ℚ) (k : ℕ) (i : ι)
    (us : List ι) : Problem := ((p,h),k,item X tag i,us.map (item X tag))

theorem problem_depth : depthOf (problem X tag p h k i us) = depth X h us := by
  simp only [problem,depthOf,List.map_map,depth]
  rfl

theorem Model.limit_le (hm : Model X tag i r v us.length M z)
    (hg : Good X u xs v) (hlen : xs.length ≤ us.length) (hsub : xs ⊆ us)
    (hd : M ≤ depth X h us + 1) :
    (stateCode z).length ≤ limit (cap (problem X tag p h k i us)) := by
  let c := cap (problem X tag p h k i us)
  have he : c = (encList itemCode (us.map (item X tag))).length + (depth X h us + 1) := by
    unfold c cap
    rw [problem_depth]
    rfl
  have hc : us.length ≤ c := by
    have := Cslib.Encoding.length_le_length_encList itemCode (us.map (item X tag))
    rw [List.length_map] at this
    omega
  have hglen : z.1.length ≤ c := by
    rw [hm.groups,encode,List.length_map]
    exact hg.cover.length_le.trans (hlen.trans hc)
  rw [stateCode,length_encProd,limit]
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply length_encList_le_mul (encList itemCode) hglen
    intro l hl
    rw [hm.groups] at hl
    obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hl
    have hlen' := (List.sublist_flatten_of_mem hg').length_le.trans
      (hg.perm.length_eq.le.trans (hlen.trans hc))
    apply length_encList_le_mul itemCode (by simpa using hlen')
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have hj' := hsub (hg.perm.mem_iff.mp (List.mem_flatten.mpr ⟨g,hg',hj⟩))
    exact (length_le_encList_of_mem _ (List.mem_map_of_mem hj' :
      item X tag j ∈ us.map (item X tag))).trans (by change _ ≤ c; omega)
  · exact length_encList_unary_le (hm.digits.trans (by change M ≤ c; omega))
      (fun d hd => (hm.small d hd).trans hc)

variable [DecidableEq ι]

theorem tick_spec (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) (hb : 0 < b)
    (hb' : (if n = 0 then k else 2) = b)
    (hn : us.Nodup) (hs : ((ys ++ now) ++ later).Perm us)
    (hd : M+1 ≤ depth X h us + 1)
    (ha : now = us.filter (fun j => decide (level h (X.height j) = n)))
    (hw : ∀ j ∈ now, Match p h k n (X.height j))
    (hg : Good X (width p h k n) ys v)
    (hm : Model X tag i (width p h k n) v us.length M z) :
    let w := lift X (width p h k n) b (accuracy p n) (join v (sing now))
    Good X (b * width p h k n) (ys ++ now) w ∧
    Model X tag i (2 * width p h k n) w us.length (M+1)
      (tick (problem X tag p h k i us) z n) := by
  have hn' := (List.nodup_append.mp (hs.nodup_iff.mpr hn)).1
  have hl : (ys ++ now).length ≤ us.length := by
    simp only [← hs.length_eq,List.length_append]
    omega
  have hsub : ys ++ now ⊆ us := fun _ hj => hs.mem_iff.mp (List.mem_append_left _ hj)
  have hj := hg.join (sing_spec hw) (List.Perm.refl _)
  have hu := width_pos hp hh hk n
  have he := (lift_spec hj hu hb (accuracy_pos hp n)).1
  have ha' := ((hm.add hg hn').advance hj hn' hl hu hb (accuracy_pos hp n))
  have hs' := ha'.limit_le (p := p) (k := k) he hl hsub hd
  refine ⟨he,?_⟩
  have hi : injectBand (problem X tag p h k i us) z n =
      advance b (accuracy p n) (item X tag i) (addNew z (now.map (item X tag))) := by
    simp only [injectBand,problem,List.filter_map,hb',ha]
    rfl
  rw [tick]
  dsimp only
  rw [hi,ite_eq_left hs']
  exact ha'

end DSA.Machine.Boxing.Layers
