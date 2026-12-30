/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeTables

@[expose] public section

/-! # Conversion of a numbered arc stream to adjacency lists -/

namespace SAP.Lower.Tape
open Game Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {l e u v : ℕ}

def outgoing (xs : List (Arc l)) (a : ℕ) :=
  (xs.filter fun x => decide (x.1 = a)).map Prod.snd

def organize (l : ℕ) (ws : List ℕ) : Source l :=
  let xs := (List.range (ws.getD 2 0)).map (extract l (ws.drop 3))
  (List.range (ws.getD 0 0)).map (outgoing xs)

theorem outgoing_time (l : ℕ) :
    ComputableInPolyTime (fun z : List (Arc l) × ℕ => outgoing z.1 z.2)
      (encProd (encList (arcCode l)) encUnary) (encList (edgeCode l)) := by
  refine (ComputableInPolyTime.map (snd _ _)).comp
    (filterWithInput (test := fun z (x : Arc l) => decide (x.1 = z.2)) (fst _ _) ?_)
  exact decide_eq' (snd _ _).fst' (fst _ _).snd'

theorem organize_time (l : ℕ) :
    ComputableInPolyTime (organize l) (encList encUnary) (sourceCode l) := by
  have hn := getD_time (id' (encIn := encList encUnary)) (const 0)
  have he := getD_time (id' (encIn := encList encUnary)) (const 2)
  have hx := mapWith (extract_time l) (listDropWithInput id' (const 3)) (range.comp he)
  exact mapWith (outgoing_time l) hx (range.comp hn)

variable (G : Table e u v l)

def arc (i : Fin e) : Arc l := ((G.left i).val,showEdge G i)

def sortedIdx (a : Fin u) (i : Fin (G.degree a)) : Fin e :=
  ((Numbering.byKey (fun j : G.Fiber a => j.val) Subtype.val_injective).symm i).val

theorem fiber_idx (a : Fin u) :
    ((List.finRange e).filter fun i => decide ((G.left i).val = a.val)) =
    List.ofFn (sortedIdx G a) := by
  have h₁ : (List.finRange e).Pairwise (· < ·) := by
    rw [show List.finRange e = List.ofFn (id : Fin e → Fin e) by simp [List.ofFn_eq_map]]
    exact List.pairwise_ofFn.mpr (fun _ _ h => h)
  have h₂ : (List.ofFn (sortedIdx G a)).Pairwise (· < ·) := by
    let _ := LinearOrder.lift' (fun j : G.Fiber a => j.val) Subtype.val_injective
    exact List.pairwise_ofFn.mpr (fun _ _ h =>
      (Fintype.orderIsoFinOfCardEq (G.Fiber a) rfl).strictMono h)
  refine List.Perm.eq_of_pairwise (fun i j _ _ h g => (lt_asymm h g).elim)
    (h₁.filter _) h₂ ((List.perm_ext_iff_of_nodup (List.nodup_finRange _ |>.filter _)
      h₂.nodup).mpr ?_)
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_ofFn]
  let r := Numbering.byKey (fun j : G.Fiber a => j.val) Subtype.val_injective
  constructor
  · intro h
    let p : G.Fiber a := ⟨i,Fin.ext h⟩
    exact ⟨r p,congrArg Subtype.val (r.symm_apply_apply p)⟩
  · rintro ⟨j,rfl⟩
    exact congrArg Fin.val (r.symm j).property

theorem outgoing_spec (a : Fin u) :
    outgoing (List.ofFn (arc G)) a.val = star G a := by
  rw [outgoing,List.ofFn_eq_map,List.filter_map,List.map_map]
  change ((List.finRange e).filter fun i => decide ((G.left i).val = a.val)).map (showEdge G) = _
  rw [fiber_idx,List.map_ofFn]
  rfl

theorem organize_spec :
    organize l (u :: l :: e :: (List.ofFn (arc G)).flatMap record) = describe G := by
  have he := extract_all (List.ofFn (arc G))
  rw [List.length_ofFn] at he
  simp only [organize,List.getD_cons_zero,List.getD_cons_succ,List.drop_succ_cons,List.drop_zero,he]
  rw [range_map]
  exact congrArg List.ofFn (funext (outgoing_spec G))

end SAP.Lower.Tape
