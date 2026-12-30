/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineMerge

@[expose] public section

/-!
# Polynomial-time small-request packing

The two rational input parameters are the desired relative slack and
the local load budget. A machine query returns the fixed lower address
of a tagged job. Mapping this query over all jobs yields a table of
addresses in input order.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Algorithm

abbrev PackData := (ℚ × ℚ) × List Item
abbrev packCode := encProd (encProd encRat encRat) (encList itemCode)
abbrev answerCode := encProd encUnary encRat

def address (p : Query) :=
  let v := combined p
  (hue v.1 p.2.1 : ℚ) * block p.1.1 p.1.2 + v.2

def solve (p : PackData) :=
  p.2.map fun i => (i.2,address (key p.1.1 p.1.2,i,p.2))

theorem address_time : ComputableInPolyTime address queryCode encRat := by
  have hp := id' (encIn := queryCode)
  have hc := hue_time.comp (combined_time.fst'.prod hp.snd'.fst')
  exact rat_add' (rat_mul' (rat_natCast.comp (unary_to_binary.comp hc))
    (block_time.comp hp.fst')) combined_time.snd'

theorem solve_time : ComputableInPolyTime solve packCode (encList answerCode) := by
  have hp := fst packCode itemCode
  have hi := snd packCode itemCode
  have he := address_time.comp ((key_time.comp hp.fst').prod (hi.prod hp.snd'))
  have hm := mapWith (hi.snd'.prod he) id' (snd _ _)
  apply hm.of_enc_eq
  intro p
  simp only [Function.comp_apply,solve]

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (tag : ι ↪ ℕ)
    {xs : List ι} {a C : ℚ}

theorem address_sharp {p : ℕ} {h : ℚ} (hp : 2 ≤ p) (hh : 0 < h) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ h) (i : ι) (hi : i ∈ xs) :
    address ((p,h),item X tag i,xs.map (item X tag)) = Sharp.pack X p h xs i := by
  have hm := combined_spec tag i hp hh hn hx (n := xs.length) le_rfl
  have hmem := hm.good.perm.mem_iff.mpr hi
  obtain ⟨hl,hil⟩ := container_spec _ i hmem
  simp only [address]
  rw [hm.groups,hue_eq _ _ _ _ hmem,← hm.address _ hl hil]
  rfl

theorem address_spec (ha : 0 < a) (h1 : a ≤ 1) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ rho a*C) (i : ι) (hi : i ∈ xs) :
    address (key a C,item X tag i,xs.map (item X tag)) = pack X a C xs i := by
  have hp : 2 ≤ order a := (show 2 ≤ 32 by omega).trans (order_ge ha h1)
  exact address_sharp X tag hp ((X.pos i).trans_le (hx i hi)) hn hx i hi

theorem solve_eq (ha : 0 < a) (h1 : a ≤ 1) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ rho a*C) :
    solve ((a,C),xs.map (item X tag)) = xs.map (fun i => (tag i,pack X a C xs i)) := by
  rw [solve,List.map_map]
  apply List.map_congr_left
  intro i hi
  exact congrArg (Prod.mk (tag i)) (address_spec X tag ha h1 hn hx i hi)

omit [DecidableEq ι] in
theorem lookup_tagged (f : ι → ℚ) (i : ι) (hi : i ∈ xs) :
    (xs.map (fun j => (tag j,f j))).lookup (tag i) = some (f i) := by
  induction xs with
  | nil => contradiction
  | cons j ys ih =>
    rw [List.map_cons,List.lookup_cons]
    by_cases h : i = j
    · simp [h]
    · have hne : tag i ≠ tag j := tag.injective.ne h
      simp [beq_eq_false_iff_ne.mpr hne,ih ((List.mem_cons.mp hi).resolve_left h)]

theorem solve_spec (a C : ℚ) (xs : List ι) (ha : 0 < a) (h1 : a ≤ 1) (hn : xs.Nodup)
    (hx : ∀ i ∈ xs, X.height i ≤ rho a*C) (i : ι) (hi : i ∈ xs) :
    (solve ((a,C),xs.map (item X tag))).lookup (tag i) = some (pack X a C xs i) := by
  rw [solve_eq X tag ha h1 hn hx]
  exact lookup_tagged tag _ i hi

end DSA.Machine.Boxing.Layers
