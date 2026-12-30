/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineKeys
public import DSA.BoxMachineRun
public import DSA.BoxSharpPointwise

@[expose] public section

/-!
# Combining columns for a single address query

Only the column of the queried label contributes a nonzero offset.
Thus the combined offset can be computed by a sum over all columns.
The groups are concatenated in order of first occurrence.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Algorithm

abbrev Result := Cells × ℚ
abbrev resultCode := encProd boxesCode encRat
abbrev Query := (ℕ × ℚ) × Item × List Item
abbrev queryCode := encProd argCode (encProd itemCode (encList itemCode))

def result (p : Problem) : Result :=
  let z := run p
  (z.1,block p.1.1 p.1.2 / p.2.1 * value z.2)

def merge (rs : List Result) : Result := ((rs.map Prod.fst).flatten,(rs.map Prod.snd).sum)

def combined (p : Query) : Result :=
  let classes := partitionBy (codeFor p.1) p.2.2
  merge (classes.map fun c => result (p.1,c.1,p.2.1,c.2))

theorem result_time : ComputableInPolyTime result problemCode resultCode := by
  have hp := id' (encIn := problemCode)
  have hw := rat_div' (block_time.comp hp.fst') (rat_natCast.comp hp.snd'.fst')
  exact run_time.fst'.prod (rat_mul' hw (value_time.comp run_time.snd'))

theorem merge_time : ComputableInPolyTime merge (encList resultCode) resultCode :=
  ((flatten _).comp (ComputableInPolyTime.map (fst boxesCode encRat))).prod (rat_sum.comp (ComputableInPolyTime.map (snd _ _)))

theorem combined_time : ComputableInPolyTime combined queryCode resultCode := by
  have hp := id' (encIn := queryCode)
  have hc := partition_time.comp (hp.fst'.prod hp.snd'.snd')
  have hf := fst (encProd argCode itemCode) classCode
  have hg := snd (encProd argCode itemCode) classCode
  have he := result_time.comp (hf.fst'.prod (hg.fst'.prod (hf.snd'.prod hg.snd')))
  have hc' := merge_time.comp (mapWith he (hp.fst'.prod hp.snd'.fst') hc)
  apply hc'.of_enc_eq
  intro x
  simp only [Function.comp_apply,combined]

variable {ι : Type} {X : Instance ι} {tag : ι ↪ ℕ} {u h : ℚ} {p k n : ℕ} {i : ι}
    {xs ys zs : List ι} {v w : Trays ι} {a b : Result}

structure Agrees (X : Instance ι) (tag : ι ↪ ℕ) (u : ℚ) (i : ι)
    (xs : List ι) (v : Trays ι) (a : Result) : Prop where
  good : Good X u xs v
  groups : a.1 = encode X tag v.groups
  address : ∀ l ∈ v.groups, i ∈ l → v.offset l i = a.2
  zero : i ∉ xs → a.2 = 0

variable [DecidableEq ι]

theorem Agrees.join (ha : Agrees X tag u i xs v a) (hb : Agrees X tag u i ys w b)
    (hp : (xs ++ ys).Perm zs) (hn : zs.Nodup) :
    Agrees X tag u i zs (Algorithm.join v w) (a.1 ++ b.1,a.2+b.2) := by
  have hdis := (List.nodup_append.mp (hp.nodup_iff.mpr hn)).2.2
  refine ⟨ha.good.join hb.good hp,?_,?_,?_⟩
  · simp [ha.groups,hb.groups,Algorithm.join,encode]
  · intro l hl hi
    change (if l ∈ v.groups then v.offset l else w.offset l) i = a.2+b.2
    split
    · rename_i h
      have hm := ha.good.perm.mem_iff.mp (List.mem_flatten.mpr ⟨l,h,hi⟩)
      rw [ha.address _ h hi,hb.zero (fun hy => hdis _ hm _ hy rfl),add_zero]
    · rename_i h
      have h' := (List.mem_append.mp hl).resolve_left h
      have hm := hb.good.perm.mem_iff.mp (List.mem_flatten.mpr ⟨l,h',hi⟩)
      rw [hb.address _ h' hi,ha.zero (fun hx => hdis _ hx _ hm rfl),zero_add]
  · intro h
    have him : i ∉ xs ++ ys := fun hm => h (hp.mem_iff.mp hm)
    simp only [List.mem_append,not_or] at him
    simp [ha.zero him.1,hb.zero him.2]

theorem result_spec (tag : ι ↪ ℕ) (i : ι) (hp : 2 ≤ p) (hh : 0 < h) (hk : 2*p ≤ k)
    (hk' : k < 4*p) (hn : xs.Nodup) (hx : ∀ j ∈ xs, X.height j ≤ h)
    (hm : ∀ j ∈ xs, denominator p h (X.height j) = k) :
    Agrees X tag (block p h) i xs (Algorithm.column X p h k xs)
      (result (problem X tag p h k i xs)) := by
  have hg := (Sharp.column_bound hp hh hk hk' hx hm).1
  have he := run_spec tag i (by omega : 0 < p) hh (by omega : 0 < k) hn hx hm
  refine ⟨hg,he.groups,?_,?_⟩
  · intro l hl hi
    rw [he.address l hl hi]
    simp only [width,pow_zero,div_one,result]
    change _ = block p h / k * value (run (problem X tag p h k i xs)).2
    ring
  · intro hi
    have hna := he.fresh (fun hj => hi (hg.perm.mem_iff.mp hj))
    simp [result,hna,value,valueFrom]

theorem combined_spec (tag : ι ↪ ℕ) (i : ι) (hp : 2 ≤ p) (hh : 0 < h)
    (hn : xs.Nodup) (hx : ∀ j ∈ xs, X.height j ≤ h) (hlen : xs.length ≤ n) :
    Agrees X tag (block p h) i xs (Algorithm.columns X p h n xs)
      (combined ((p,h),item X tag i,xs.map (item X tag))) := by
  let f := fun j => denominator p h (X.height j)
  let summary := fun ys => merge ((partitionBy f ys).map fun c =>
    result (problem X tag p h c.1 i c.2))
  have he : combined ((p,h),item X tag i,xs.map (item X tag)) = summary xs := by
    simp only [combined,partitionBy_map,List.map_map]
    rfl
  rw [he]
  have empty : Agrees X tag (block p h) i [] (blank ι) (summary []) := by
    refine ⟨by constructor <;> simp [blank],rfl,?_,?_⟩
    · simp [blank]
    · exact fun _ => rfl
  clear he
  induction n generalizing xs with
  | zero =>
    have hz : xs = [] := by simpa using hlen
    rw [hz,Algorithm.columns]
    exact empty
  | succ n ih =>
    cases xs with
    | nil => exact empty
    | cons j xs =>
      let q := fun a => decide (f a = f j)
      let yes := (j::xs).filter q
      let no := (j::xs).filter fun a => !q a
      have hpart : (yes ++ no).Perm (j::xs) := List.filter_append_perm q _
      have hno : no.length < (j::xs).length := shorter (i := j) (p := q)
        (List.mem_cons_self ..) (by simp [q])
      have hsub (a : ι) (ha : a ∈ no) := hx a (List.mem_filter.mp ha).1
      have hr := ih (xs := no) (hn.filter _) hsub (by omega)
      have hrnd := round_spec (p := p) (by omega) (X.pos j) (hx _ (List.mem_cons_self ..))
      have hl := result_spec (xs := yes) tag i hp hh hrnd.1 hrnd.2.1 (hn.filter _)
        (fun a ha => hx a (List.mem_filter.mp ha).1)
        (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
      rw [Algorithm.columns]
      unfold summary
      rw [partitionBy_cons]
      exact hl.join hr hpart hn

end DSA.Machine.Boxing.Layers
