/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeDecode

@[expose] public section

/-! # Fixed-alphabet permutation tables and edge lists -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {l : ℕ}

def images (p : Equiv.Perm (Fin l)) := List.ofFn fun i => (p i).val

theorem images_inj : Function.Injective (images (l := l)) :=
  fun _ _ h => Equiv.ext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

def seek : List (Equiv.Perm (Fin l)) → List ℕ → Equiv.Perm (Fin l)
  | [],_ => Equiv.refl _
  | p :: ps,x => if x = images p then p else seek ps x

theorem seek_images (p : Equiv.Perm (Fin l)) (ps : List (Equiv.Perm (Fin l))) (h : p ∈ ps) :
    seek ps (images p) = p := by
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    rw [seek]
    split
    · exact (images_inj ‹_›).symm
    · exact ih ((List.mem_cons.mp h).resolve_left (fun h => by subst a;contradiction))

theorem seek_time (ps : List (Equiv.Perm (Fin l))) :
    ComputableInPolyTime (seek ps) (encList encUnary) (permCode l) := by
  induction ps with
  | nil => exact const (Equiv.refl _)
  | cons p ps ih => exact ite_decide (decide_eq' id' (const (images p))) (const p) ih

def catalogue (l : ℕ) :=
  List.ofFn (Numbering.byKey (images (l := l)) images_inj).symm

def restore (l : ℕ) := seek (catalogue l)

theorem restore_images (p : Equiv.Perm (Fin l)) : restore l (images p) = p := by
  apply seek_images
  exact List.mem_ofFn.mpr ⟨_,Equiv.symm_apply_apply _ p⟩

abbrev Arc (l : ℕ) := ℕ × Edge l
def arcCode (l : ℕ) := encProd encUnary (edgeCode l)
def record (z : Arc l) := z.1 :: z.2.1 :: images z.2.2

def extract (l : ℕ) (xs : List ℕ) (i : ℕ) : Arc l :=
  let p := xs.drop ((l+2)*i)
  (p.getD 0 0,p.getD 1 0,restore l ((p.drop 2).take l))

theorem extract_time (l : ℕ) : ComputableInPolyTime (fun z : List ℕ × ℕ => extract l z.1 z.2)
    (encProd (encList encUnary) encUnary) (arcCode l) := by
  have hp := listDropWithInput (fst (encList encUnary) encUnary) (unary_mul' (const (l+2)) (snd _ _))
  exact (getD_time hp (const 0)).prod ((getD_time hp (const 1)).prod
    ((seek_time (catalogue l)).comp (listTakeWithInput (listDropWithInput hp (const 2)) (const l))))

theorem record_length (a : Arc l) : (record a).length = l+2 := by simp [record,images]

theorem extract_head (a : Arc l) (xs : List ℕ) : extract l (record a ++ xs) 0 = a := by
  have h : (images a.2.2 ++ xs).take l = images a.2.2 := by
    rw [List.take_append_of_le_length (by simp [images])]
    simp [images]
  simp [extract,record,h,restore_images]

theorem extract_tail (a : Arc l) (xs : List ℕ) (i : ℕ) :
    extract l (record a ++ xs) (i+1) = extract l xs i := by
  have h : (record a ++ xs).drop ((l+2)*(i+1)) = xs.drop ((l+2)*i) := by
    rw [Nat.mul_succ,List.drop_append,record_length,Nat.add_sub_cancel]
    simp [List.drop_eq_nil_of_le (show (record a).length ≤ (l+2)*i+(l+2) by rw [record_length];omega)]
  unfold extract
  rw [h]

theorem extract_all (xs : List (Arc l)) :
    (List.range xs.length).map (extract l (xs.flatMap record)) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.flatMap_cons,extract_head]
    simp only [Function.comp_def,extract_tail,ih]

end SAP.Lower.Tape
