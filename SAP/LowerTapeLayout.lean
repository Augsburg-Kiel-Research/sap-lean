/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeCopies

@[expose] public section

/-! # Preserving point equality and rank multiplicities in encoded lists -/

namespace SAP.Lower.Tape
noncomputable section

variable {n m : ℕ}

structure Layout (T : Tests n m) (xs : List Entry) where
  point : Fin n → ℕ
  same : ∀ i j, point i = point j ↔ T.point i = T.point j
  tags : Fin m ≃ Fin m
  cover : Cover (fun i => (point i,(tags (T.rank i)).val)) xs

namespace Layout

def enumeration {Ω X : Type} [Fintype Ω] [Fintype X] (q : Ω → Fin 4 → X)
    (code : X → ℕ) (hinj : Function.Injective code) {qs : TestsList}
    (c : Cover (fun i => List.ofFn (fun j => code (q i j))) qs) :
    Layout (Enumeration.tests q) (columns qs) := by
  let e := Fintype.equivFin (Ω × Fin 4)
  let t := Fintype.equivFin Ω
  let g (i : Ω × Fin 4) := q i.1 i.2
  let tags := t.symm.trans (c.addr.symm.trans (finCongr c.length))
  have hi : Function.Injective (Enumeration.code (X := X)) :=
    fun _ _ he => (Fintype.equivFin X).injective (Fin.ext he)
  refine ⟨fun i => code (g (e.symm i)),fun i j => hinj.eq_iff.trans hi.eq_iff.symm,tags,?_⟩
  let a := c.zip.prod
    (g := fun w => w.1.map (fun p => (p,w.2)))
    (h := fun i j => (code (q i j),(c.addr.symm i).val))
    (fun i => (Cover.ofFn (fun j => code (q i j))).map (fun p => (p,(c.addr.symm i).val)))
  refine a.reindex e _ ?_
  intro i
  change (code (g (e.symm (e i))),(tags (t (e.symm (e i)).1)).val) = _
  rw [Equiv.symm_apply_apply]
  simp [tags,g]

variable {T : Tests n m} {xs : List Entry} (A : Layout T xs)

def pad (a : ℕ) : Layout (T.pad a) (padRows a m xs) := by
  let e := Tests.index a n
  let t := Tests.index a m
  let tags := t.trans ((Equiv.prodCongr (Equiv.refl _) A.tags).trans finProdFinEquiv)
  refine ⟨fun i => A.point (e i).2,fun _ _ => A.same _ _, tags,?_⟩
  let c := ((Cover.ofRange a).cross A.cover).map (fun z => (z.2.1,z.2.2 + m*z.1))
  refine c.reindex e.symm _ ?_
  intro i
  change (A.point (e (e.symm i)).2,
    (tags (t.symm ((e (e.symm i)).1,T.rank (e (e.symm i)).2))).val) = _
  rw [Equiv.apply_symm_apply]
  simp [tags,finProdFinEquiv_apply_val]

def record (D : ℕ) (z : Fin D × Fin n) : Entry :=
  (Plan.key (A.point z.2) z.1,Gadget.label (finProdFinEquiv (A.tags (T.rank z.2),z.1)))

def sorted (D : ℕ) : Cover (A.record D) (ordered D xs) :=
  (((Cover.ofRange D).cross A.cover).map
    (fun z => (z.2.1*D+z.1,z.1 + D*z.2.2 + 1))).sort cmp

end Layout
end
end SAP.Lower.Tape
