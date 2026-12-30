/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.OuterChoice

@[expose] public section

namespace SAP.Outer
open Contact Contact.Drawing Dissection Finset
open Quantitative.Cutoff (shortCutoff)
variable {ι : Type} [DecidableEq ι] {P : Classes ι} {y : ι → ℝ} {l u : Finset ι}
    {far col : Bool} {i j : ι}

variable (P) (t : Finset (Place P.X))

def flag (p : Place P.X) := decide (p.val.1 ∈ P.S)
def pieces (a : Bool) := t.filter (fun p => flag P p = a)

theorem across (i : Copy P.X) :
    i ∈ both (pieces P t) ↔ i.1 ∈ t ∧ flag P i.1 = i.2 := by
  obtain ⟨p,a⟩ := i
  rw [mem_both,pieces,mem_filter]

theorem split_legal (h : Legal (Contact.data P.X).ok t) :
    Legal (data P.X).ok (both (pieces P t)) := by
  rintro ⟨p,a⟩ hp ⟨q,b⟩ hq ne
  obtain ⟨hp,ha⟩ := (across P t _).mp hp
  obtain ⟨hq,hb⟩ := (across P t _).mp hq
  apply h p hp q hq
  intro he
  exact ne (Prod.ext he (ha.symm.trans ((congrArg (flag P) he).trans hb)))

theorem split_sum (h : Legal (Contact.data P.X).ok t) :
    (both (pieces P t)).sum (data P.X).weight = t.sum (Contact.data P.X).weight := by
  rw [← (data P.X).profit (split_legal P t h),← (Contact.data P.X).profit h]
  congr 1
  ext i
  constructor
  · intro hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨_,((across P t _).mp hp).1,rfl⟩
  · intro hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨(p,flag P p),(across P t _).mpr ⟨hp,rfl⟩,rfl⟩

end SAP.Outer
