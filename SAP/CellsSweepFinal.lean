/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepVerify

@[expose] public section

/-! The full solver requires only input data, a menu, a gap solver and a shift. Every admissible comparison is dominated by the same output. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


namespace Job
variable (D : Job X m)

def rootTiles := tiles D 0 0 D.bottom D.rows

theorem root_good : ∀ e ∈ D.rootTiles, StepOK D 0 0 D.bottom e :=
  tiles_ok (.inl ⟨rfl,rfl⟩) D.rows_ok

def choices :=
  ((D.regions 0).filter fun J => decide
    (J.l = 0 ∧ J.v = m ∧ J.P.previous = none ∧ J.B.following = none)) ×ˢ [false,true]

def solutions :=
  D.choices.filterMap fun z =>
    (zeroRow D D.bottom z.1.src (z.1.dst z.2) D.rootTiles).map (result D)

def run := X.best D.solutions

theorem valid : X.Valid D.run := by
  apply X.best_valid
  intro b hb
  obtain ⟨⟨J,f⟩,hj,hy⟩ := List.mem_filterMap.mp hb
  obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨hj,hh⟩ := List.mem_filter.mp (List.mem_product.mp hj).1
  obtain ⟨hl,hu,hp,hb⟩ := of_decide_eq_true hh
  have ht := (region_iff.mp hj).1
  have hr := (zeroRow_spec D.root_good (p := J.src) (b := J.dst f) ht D.low.height).1 _ hF
  exact (hr.complete hl hu (by omega) hp hb).1

end Job

variable {pay : ℤ → ι → ℚ}

theorem Comparison.score (h : Comparison D L w pay) (hm : 0 < m) :
    L.earnings X w 0 m + Tiny.Layer.credit D.T (pay (D.bottom+1)) 0 m ≤
      X.value D.run.tasks := by
  let J := spanKey D L w 0 0 m
  have ha : Scale D 0 0 D.bottom := ⟨.inl ⟨rfl,rfl⟩,fun _ => D.low⟩
  obtain ⟨hp,hb⟩ := h.sample.ends 0
  obtain ⟨out,es,ht,_,hs⟩ := h.chain h.rows ha le_rfl hb (Nat.zero_le m) hp
    (fun t _ _ => h.sample.physical.slack_ge _ D.hr t) (flag := false)
    (fun h => False.elim (Bool.false_ne_true h))
  have hz := zeroRow_spec D.root_good (p := J.src) (b := J.dst out) hm D.low.height
  obtain ⟨F,hF,he⟩ := hz.2 es ht
  have hend := frameEnds (L := L) (T := D.T) (w := w) (R := D.R)
  have hc := (hz.1 _ hF).complete rfl rfl hm hend.1 hend.2
  have hr : J ∈ D.regions 0 := Job.region_iff.mpr ⟨hm,le_rfl,hp,hb⟩
  have hj : (J,out) ∈ D.choices := List.mem_product.mpr ⟨List.mem_filter.mpr
    ⟨hr,decide_eq_true ⟨rfl,rfl,hend⟩⟩,by cases out <;> simp⟩
  have hy : result D F ∈ D.solutions :=
    List.mem_filterMap.mpr ⟨(J,out),hj,Option.map_eq_some_iff.mpr ⟨F,hF,rfl⟩⟩
  rw [bundle_credit D.root_good ht] at he
  exact ((hs.trans he).trans_eq hc.2.symm).trans (X.le_best hy)

end Scene
end SAP.Quantitative.Saturation
