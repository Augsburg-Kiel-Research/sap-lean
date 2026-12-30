/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsJointSound
public import SAP.CellsJointPath

@[expose] public section

/-! A rational implementation of the joint solver. Each output combines
the explicit path with the DSA placements of the accepted tasks. -/
namespace SAP.Cells.Board
open DSA.Box Explicit Fixed.Config

variable {ι : Type} {I : Instance ι} {m k : ℕ} (B : Board I m k)
    [DecidableEq ι] [Fintype ι]

def verify (I : Instance ι) (a : Answer ι) : Bool :=
  decide ((∀ i ∈ a.tasks, 0 ≤ a.addr i ∧ a.addr i + I.height i ≤ I.capacity) ∧
    ∀ i ∈ a.tasks, ∀ j ∈ a.tasks, i ≠ j → I.Meet i j →
      a.addr i + I.height i ≤ a.addr j ∨ a.addr j + I.height j ≤ a.addr i)

theorem verify_iff {a : Answer ι} : verify I a = true ↔ I.Valid a := by
  rw [verify,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hs⟩
    constructor
    · exact fun i hi => Rat.cast_nonneg.mpr (hb _ hi).1
    · intro i hi
      exact_mod_cast (hb _ hi).2
    · intro i hi j hj hn hm
      exact_mod_cast hs i hi j hj hn hm
  · intro h
    constructor
    · intro i hi
      exact ⟨Rat.cast_nonneg.mp (h.bottom i hi),by exact_mod_cast h.top i hi⟩
    · intro i hi j hj hn hm
      exact_mod_cast h.sep i hi j hj hn hm

def group (f : ι → Option (Fin k)) (c : Fin k) := B.T.ids.filter fun i => f i == some c

omit [Fintype ι] [DecidableEq ι] in
theorem grouped {i : ι} {c : Fin k} {f : ι → Option (Fin k)} :
    i ∈ B.group f c ↔ f i = some c := by simp [group,B.T.all]

structure Bounds : Prop where
  positive : ∀ c, 0 < B.width c
  bottom : ∀ c, 0 ≤ B.lo c
  top : ∀ c, B.lo c + B.width c ≤ I.capacity
  sep : ∀ c d, c ≠ d → B.lo c + B.width c ≤ B.lo d ∨ B.lo d + B.width d ≤ B.lo c

theorem prepared (hb : B.Bounds) {C : Fixed.Config I m k}
    (hw : C.width = B.width) {h : History ι k} (ho : C.ok h) :
    Ready I C.η B.lo B.width (B.group (assigns h)) (assigns h) := by
  have hm (j : Fin k × ι) : ∑ i ∈ tests I (assigns h) j, C.means (assigns h) i ≤
      (1-2*C.η)*C.n := (C.true_test ho.1.1 j).le.trans (ho.2 j)
  refine ⟨hb.positive,hb.bottom,hb.top,hb.sep,fun _ => B.T.nodup.filter _,
    fun _ _ => B.grouped,?_,?_⟩
  · intro c i hi
    have h' := ho.1.2 (i,c) ((pair_iff ho.1.1).mp (B.grouped.mp hi))
    simp [allowed,hw] at h'
    exact h'.2.2
  · intro c t
    have hp : (B.group (assigns h) c).Perm (members (assigns h) c) := by
      apply (List.perm_ext_iff_of_nodup (B.T.nodup.filter _) (Finset.nodup_toList _)).mpr
      exact fun _ => B.grouped.trans mem_members.symm
    rw [amount, (hp.map _).sum_eq,← amount,members_load,← hw]
    exact all_slots I C.width (assigns h) C.positive C.upper C.n_pos hm c t

def read (η : ℚ) (w : Graph.W ι B.Arc k) : Answer ι :=
  let f := assigns w.2
  combine (B.explicitAnswer w.1) (assigned f)
    (addresses I η B.lo B.width (B.group f) f)

theorem read_ok (hb : B.Bounds) {C : Fixed.Config I m k} (hT : C.T = B.T)
    (hw : C.width = B.width) {w : Graph.W ι B.Arc k} (ho : Graph.ok C B.graph w) :
    I.Valid (B.read C.η w) ∧
      I.value B.base.tasks + B.graph.net I w ≤ I.value (B.read C.η w).tasks := by
  obtain ⟨h,v,hv⟩ := ho
  obtain ⟨ha,hv',hf⟩ := B.read_path hT hv
  have g := B.prepared hb hw h
  have hs := g.fits C.accuracy C.upper (fun i hi => (assigned_iff (assigns w.2) i).mp hi)
  obtain ⟨hvalid,hval⟩ := combine_valid (lo := B.lo) (w := B.width) ha hs (by
    intro i hi
    obtain ⟨c,hc⟩ := (assigned_iff (assigns w.2) i).mp hi
    exact ⟨c,hf (i,c) ((pair_iff h.1.1).mp hc),
      g.in_cell C.accuracy C.upper (B.grouped.mpr hc)⟩)
  refine ⟨hvalid,?_⟩
  rw [read,hval,profit_eq h.1.1,Graph.net]
  linarith

def config (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) : Fixed.Config I m k where
  T := B.T
  η := η
  P := 0
  N := 2+Fintype.card ι+m+k
  width := B.width
  permit := fun _ _ => true
  positive := hb.positive
  accuracy := hη
  upper := h1
  price := le_rfl
  slots := by omega
  padded := by omega

def candidate (C : Fixed.Config I m k) : Answer ι :=
  let w := (Graph.play C B.graph).1
  if C.ok w.2 then B.read C.η w else B.base

def outputs (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32) : List (Answer ι) :=
  let C := B.config hb η hη h1
  B.base :: (B.T.ids.map fun i => B.candidate (C.guess i)).filter (verify I)

theorem outputs_valid (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32)
    (b : Answer ι) (h : b ∈ B.outputs hb η hη h1) : I.Valid b := by
  rcases List.mem_cons.mp h with rfl|h
  · exact (run_allowed I B.grid B.permit B.T.ids).1
  · exact verify_iff.mp (List.mem_filter.mp h).2

theorem solve (hb : B.Bounds) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32)
    (a : Answer ι) (x : ι → Fin k → ℚ)
    (ha : Allowed I B.grid B.permit B.T.ids a)
    (A : Fractional I B.width η x)
    (hf : ∀ i c, 0 < x i c → Free I B.lo B.width a i c) :
    ∃ b ∈ B.outputs hb η hη h1,
      I.value a.tasks + (1-11*η)*fractionalValue I x ≤ I.value b.tasks := by
  let C := B.config hb η hη h1
  obtain ⟨p,hr,hp,hcomp,hv⟩ := B.comparison ha hf
  have he := Graph.some_guess C B.graph p A (fun i c hc => ⟨rfl,hp i c hc⟩)
    hr hcomp (by simp only [C,config]; omega) (by simp only [C,config]; omega)
  change -B.graph.charge p B.T.ids.reverse + (1-11*η)*fractionalValue I x ≤ 0 ∨
    ∃ i ∈ B.T.ids, Graph.ok (C.guess i) B.graph (Graph.play (C.guess i) B.graph).1 ∧
      -B.graph.charge p B.T.ids.reverse + (1-11*η)*fractionalValue I x ≤
        Graph.net I B.graph (Graph.play (C.guess i) B.graph).1 at he
  rcases he with he | ⟨i,hi,ho,hl⟩
  · exact ⟨B.base,List.mem_cons_self,by linarith⟩
  · obtain ⟨hvalid,hval⟩ := B.read_ok hb rfl rfl ho
    have hc : B.candidate (C.guess i) =
        B.read (C.guess i).η (Graph.play (C.guess i) B.graph).1 := by
      simp only [candidate,ite_eq_left ho.1]
    refine ⟨B.candidate (C.guess i),List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨i,hi,rfl⟩,verify_iff.mpr (hc.symm ▸ hvalid)⟩),?_⟩
    rw [hc]
    linarith

end SAP.Cells.Board
