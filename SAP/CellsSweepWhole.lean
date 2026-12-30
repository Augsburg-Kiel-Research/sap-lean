/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsSweepDue

@[expose] public section

/-! Every nonordinary run is represented by a gap or an already optimized higher row. A comparison uses only its two endpoints. -/
namespace SAP.Quantitative.Saturation
open Finset Price Tiny

namespace Scene
open Cells

open Path.Sweep (Here)
variable {ι : Type} {X : Instance ι} {m : ℕ} [LinearOrder ι] [Fintype ι]
  {D : Job X m} {L : Scene ι} {w : ι → ℕ} {a l u t v s : ℕ} {g : ℤ}
  {p b r' : Vertex ι} {x y c : ℚ} {F G : Parcel ι}


open Tiny.Layer (contained credit)
variable {pay : ℤ → ι → ℚ} {rs : List (Record ι)} {J : Region ι} {flag : Bool}

def fenceAt (D : Job X m) (L : Scene ι) (w : ι → ℕ) (x : ℚ) (t : ℕ) := L.gate D.T D.R w x t
def endpoint (D : Job X m) (L : Scene ι) (w : ι → ℕ) (x : ℚ) (t : ℕ) (flag : Bool) :
    Vertex ι := (fenceAt D L w x t,t,flag)
def spanKey (D : Job X m) (L : Scene ι) (w : ι → ℕ) (x : ℚ) (l v : ℕ) : Region ι :=
  ⟨l,v,fenceAt D L w x l,fenceAt D L w x v⟩

structure CoversRow (D : Job X m) (L : Scene ι) (w : ι → ℕ) (pay : ℤ → ι → ℚ) (g : ℤ)
    (rs : List (Record ι)) : Prop where
  ok : TableOK D g rs
  score : ∀ l v, spanKey D L w (cutoff D.a g) l v ∈ D.regions (cutoff D.a g) →
    L.High D.T D.R l (v-1) (level D.a g) →
    ∃ r ∈ rs, r.key = spanKey D L w (cutoff D.a g) l v ∧ due D L w pay g l v ≤ r.saved.credit

theorem CoversRow.base (ht : D.R < level D.a g) : CoversRow D L w pay g [] := by
  refine ⟨by simp [TableOK],?_⟩
  intro l v hm hh
  have hl : l < v := (Job.region_iff.mp hm).1
  exact False.elim (ht.not_ge ((hh _ le_rfl (Nat.le_sub_one_of_lt hl)).trans
    (least_top _ _ _ _ _)))

def Realizes (D : Job X m) (L : Scene ι) (w : ι → ℕ) (pay : ℤ → ι → ℚ)
    (x y : ℚ) (g : ℤ) (rs : List (Record ι)) (l v : ℕ) (flag : Bool) :=
  ∃ e ∈ tiles D x y g rs,
    e.src = endpoint D L w x l flag ∧
    e.dst = endpoint D L w x v true ∧
    (x = cutoff D.a g → Emits D g L e) ∧
    due D L w pay (g+1) l v ≤ e.credit

namespace Comparison
variable (h : Comparison D L w pay)
include h

theorem whole (hr : CoversRow D L w pay (g+1) rs) (ha : Scale D x y g)
    (hj : spanKey D L w x l v ∈ D.regions x)
    (h₀ : L.High D.T D.R l (v-1) y)
    (hn : ∀ t, l ≤ t → t < v → ¬ L.Ordinary D.T D.R (level D.a (g+1)) t) :
    Realizes D L w pay x y g rs l v false := by
  let J := spanKey D L w x l v
  have hl : l < v := (Job.region_iff.mp hj).1
  have hu : v ≤ m := (Job.region_iff.mp hj).2.1
  rcases lt_or_ge D.R (level D.a (g+1)) with hh|hh
  · have hq : L.Quiet D.T l v := ⟨⟨hl,hu⟩,fun t ht ht' A ha =>
      hn t ht ht' ⟨⟨A,ha⟩,(least_top _ _ _ _ _).trans_lt hh⟩⟩
    have hg : gapPass D x y J.l J.v J.P J.B := h.sample.gap_pass ha.proper h₀ hq
    refine ⟨gapStep D g J.l J.v J.P J.B,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨J,hj,List.mem_append_left _ ?_⟩),rfl,rfl,?_,?_⟩
    · rw [ite_eq_left hg]; exact List.mem_cons_self
    · intro he
      refine (gap_step_ok hg).reports he L w ⟨h.sample,h.side,?_⟩
      exact fun _ ht hu' => hq.blank_eq h.sample ht hu'
    rw [due,hq.none_paid h.sample,zero_add]
    exact h.central _ _ _ hq
  have high : L.High D.T D.R l (v-1) (level D.a (g+1)) := by
    intro t ht ht'
    by_contra! hlt
    apply hn _ ht (by omega)
    refine ⟨?_,hlt⟩
    rcases least_cases D.T L D.R t (r X) with he|⟨A,hA,_⟩|⟨A,j,hp,_⟩
    · exact False.elim (hh.not_gt (he.symm.trans_lt hlt))
    · exact ⟨A,hA⟩
    exact ⟨A,hp.1⟩
  have hk : J.reduce X (cutoff D.a (g+1)) = spanKey D L w (cutoff D.a (g+1)) l v := by
    dsimp only [J,Region.reduce,spanKey,fenceAt]
    rw [gate_visible ha.proper.lower.1,gate_visible ha.proper.lower.1]
  have hkey := D.region_project hj ha.proper.lower.1
  rw [hk] at hkey
  obtain ⟨r,hrr,hrk,hs⟩ := hr.score l v hkey high
  have hf := hr.ok r hrr
  rw [hrk] at hf
  have hp := h.sample.lift_pass ha.proper hl high rfl rfl rfl rfl hf
  refine ⟨liftStep D g J.l J.v J.P J.B r.saved,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨J,hj,List.mem_append_right _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr
      ⟨hrr,decide_eq_true ⟨hrk.trans hk.symm,hp⟩⟩,rfl⟩)⟩),rfl,rfl,?_,hs⟩
  intro he
  subst x
  exact lift_reports high h.sample.witnesses hl hu

end Comparison

end Scene
end SAP.Quantitative.Saturation
