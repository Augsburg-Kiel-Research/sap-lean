/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSharpMachine
public import SAP.Basic

@[expose] public section

/-!
# Packing a collection of cells at the original capacity

The input gives a rational accuracy, then one record per cell consisting
of its bottom, width and the tagged tasks assigned to it. The output has
one list of absolute addresses per cell, in the same order as the input.
Only the supplied list of tasks is packed. In particular no new tasks
are needed when a bound on the peak is loose.
-/

namespace SAP.Cells
open DSA.Box DSA.Machine.Boxing DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def budget (η w : ℚ) : ℚ := (1 - 2*η) * w

/-- This threshold pays for both the random thinning and the final packing. -/
def delta (η : ℚ) : ℚ := min (η^3) ((1-2*η) * rho η)

theorem delta_eq (η : ℚ) :
    delta η = min (η^3) ((1-2*η) * (η/(2*10^13*(⌈32/η⌉₊:ℚ)^7))) := rfl

theorem delta_pos {η : ℚ} (h : 0 < η) (h' : η ≤ 1/32) : 0 < delta η :=
  lt_min (pow_pos h _) (mul_pos (by linarith) (rho_pos h))

theorem delta_le_cube (η : ℚ) : delta η ≤ η^3 := min_le_left _ _

theorem delta_time : ComputableInPolyTime delta encRat encRat :=
  rat_min.comp ((rat_pow' id' (const 3)).prod
    (rat_mul' (rat_sub' (const 1) (rat_mul' (const 2) id')) rho_time))

theorem budget_time : ComputableInPolyTime (fun p : ℚ × ℚ => budget p.1 p.2)
    (encProd encRat encRat) encRat :=
  rat_mul' (rat_sub' (const 1) (rat_mul' (const 2) (fst _ _))) (snd _ _)

theorem budget_nonneg {η w : ℚ} (h' : η ≤ 1/32) (hw : 0 ≤ w) :
    0 ≤ budget η w := mul_nonneg (by linarith) hw

theorem budget_le {η w : ℚ} (h : 0 < η) (hw : 0 ≤ w) :
    (1+η)*budget η w ≤ w := by
  rw [budget,← mul_assoc]
  exact mul_le_of_le_one_left hw (by nlinarith [sq_nonneg η])

theorem height_le {η w : ℚ} (hw : 0 ≤ w) :
    delta η * w ≤ rho η * budget η w := by
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hw).trans_eq ?_
  unfold budget
  ring

abbrev Record := (ℚ × ℚ) × List Item
abbrev recordCode := encProd (encProd encRat encRat) (encList itemCode)

def fill (d : ℚ × Record) : List (ℕ × ℚ) :=
  let loc := solve ((d.1,budget d.1 d.2.1.2),d.2.2)
  loc.map fun z => (z.1,d.2.1.1 + z.2)

def fillAll (d : ℚ × List Record) : List (List (ℕ × ℚ)) :=
  d.2.map fun r => fill (d.1,r)

theorem fill_time : ComputableInPolyTime fill (encProd encRat recordCode) (encList answerCode) := by
  have hp := fst encRat recordCode
  have hr := snd encRat recordCode
  have hb := budget_time.comp (hp.prod hr.fst'.snd')
  have hs := solve_time.comp ((hp.prod hb).prod hr.snd')
  have hz := snd encRat answerCode
  exact mapWith (hz.fst'.prod (rat_add' (fst _ _) hz.snd')) hr.fst'.fst' hs

theorem fillAll_time : ComputableInPolyTime fillAll (encProd encRat (encList recordCode))
    (encList (encList answerCode)) :=
  mapWith fill_time (fst _ _) (snd _ _)

variable {ι κ : Type} [DecidableEq ι] (X : DSA.Instance ι) (tag : ι ↪ ℕ)
    {η w b : ℚ} {xs : List ι}

def addressAt (X : DSA.Instance ι) (η b w : ℚ) (xs : List ι) (i : ι) : ℚ :=
  b + Algorithm.pack X η (budget η w) xs i

theorem fill_eq (h : 0 < η) (h' : η ≤ 1/32) (hw : 0 ≤ w)
    (hn : xs.Nodup) (hx : ∀ i ∈ xs, X.height i ≤ delta η * w) :
    fill (η,(b,w),xs.map (item X tag)) =
      xs.map (fun i => (tag i,addressAt X η b w xs i)) := by
  have ha := solve_eq X tag h (by linarith) hn
    (fun i hi => (hx i hi).trans (height_le hw))
  simp only [fill,ha,List.map_map]
  rfl

theorem addressAt_inside (h : 0 < η) (h' : η ≤ 1/32) (hw : 0 ≤ w)
    (hl : ∀ t, amount X xs t ≤ budget η w)
    (hx : ∀ i ∈ xs, X.height i ≤ delta η * w) :
    let y := addressAt X η b w xs
    (∀ i ∈ xs, b ≤ y i ∧ y i + X.height i ≤ b+w) ∧
    ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → X.Meet i j →
        y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i := by
  have hy := Algorithm.pack_spec h (by linarith) (budget_nonneg h' hw) hl
    (fun i hi => (hx i hi).trans (height_le hw))
  dsimp only [addressAt]
  constructor
  · intro i hi
    rw [add_assoc]
    exact ⟨le_add_of_nonneg_right (hy.bottom i hi),
      add_le_add_right ((hy.top i hi).trans (budget_le h hw)) _⟩
  · intro i hi j hj hij hm
    rw [add_assoc,add_assoc]
    exact (hy.sep i hi j hj hij hm).imp (fun ht => add_le_add_right ht _)
      (fun ht => add_le_add_right ht _)

variable {I : Instance ι} {lo width : κ → ℚ} {group : κ → List ι} {f : ι → Option κ}

/-- Input order is arbitrary. An assignment can leave a task unselected. -/
structure Ready (I : Instance ι) (η : ℚ) (lo width : κ → ℚ)
    (group : κ → List ι) (f : ι → Option κ) : Prop where
  positive : ∀ c, 0 < width c
  bottom : ∀ c, 0 ≤ lo c
  top : ∀ c, lo c + width c ≤ I.capacity
  sep : ∀ c d, c ≠ d → lo c + width c ≤ lo d ∨ lo d + width d ≤ lo c
  nodup : ∀ c, (group c).Nodup
  assigned : ∀ c i, i ∈ group c ↔ f i = some c
  small : ∀ c i, i ∈ group c → I.height i ≤ delta η * width c
  load : ∀ c t, amount I.toInstance (group c) t ≤ budget η (width c)

def addresses (I : Instance ι) (η : ℚ) (lo width : κ → ℚ)
    (group : κ → List ι) (f : ι → Option κ) (i : ι) : ℚ :=
  (f i).elim 0 fun c => addressAt I.toInstance η (lo c) (width c) (group c) i

theorem Ready.eq (g : Ready I η lo width group f) {c : κ} {i : ι} (hi : i ∈ group c) :
    addresses I η lo width group f i = addressAt I.toInstance η (lo c) (width c) (group c) i := by
  rw [addresses,(g.assigned c i).mp hi]
  rfl

theorem Ready.output (g : Ready I η lo width group f) (h : 0 < η) (h' : η ≤ 1/32)
    (cs : List κ) :
    fillAll (η,cs.map (fun c => ((lo c,width c),(group c).map (item I.toInstance tag)))) =
      cs.map (fun c => (group c).map (fun i => (tag i,addresses I η lo width group f i))) := by
  rw [fillAll,List.map_map]
  apply List.map_congr_left
  intro c _
  dsimp only [Function.comp_apply]
  rw [fill_eq I.toInstance tag h h' (g.positive c).le (g.nodup c) (g.small c)]
  exact List.map_congr_left fun i hi => congrArg (Prod.mk (tag i)) (g.eq hi).symm

theorem Ready.in_cell (g : Ready I η lo width group f) (h : 0 < η) (h' : η ≤ 1/32)
    {c : κ} {i : ι} (hi : i ∈ group c) :
    let y := addresses I η lo width group f
    lo c ≤ y i ∧ y i + I.height i ≤ lo c + width c := by
  dsimp only
  rw [g.eq hi]
  exact (addressAt_inside I.toInstance h h' (g.positive c).le (g.load c) (g.small c)).1 i hi

theorem Ready.fits (g : Ready I η lo width group f) (h : 0 < η) (h' : η ≤ 1/32)
    {s : Finset ι} (hs : ∀ i ∈ s, ∃ c, f i = some c) :
    I.Fits s (fun i => (addresses I η lo width group f i : ℝ)) := by
  have get {i : ι} (hi : i ∈ s) : ∃ c, i ∈ group c := by
    obtain ⟨c,hc⟩ := hs i hi
    exact ⟨c,(g.assigned c i).mpr hc⟩
  constructor
  · intro i hi
    obtain ⟨c,hi⟩ := get hi
    exact_mod_cast (g.bottom c).trans (g.in_cell h h' hi).1
  · intro i hi
    obtain ⟨c,hi⟩ := get hi
    exact_mod_cast (g.in_cell h h' hi).2.trans (g.top c)
  · intro i hi j hj hij hm
    obtain ⟨c,hi⟩ := get hi
    obtain ⟨d,hj⟩ := get hj
    by_cases he : c = d
    · subst d
      rw [g.eq hi,g.eq hj]
      exact_mod_cast (addressAt_inside (b := lo c) I.toInstance h h'
        (g.positive c).le (g.load c) (g.small c)).2 i hi j hj hij hm
    · obtain ⟨hb,ht⟩ := g.in_cell h h' hi
      obtain ⟨hb',ht'⟩ := g.in_cell h h' hj
      exact_mod_cast (g.sep c d he).imp (fun hl => ht.trans (hl.trans hb'))
        (fun hl => ht'.trans (hl.trans hb))

end SAP.Cells
