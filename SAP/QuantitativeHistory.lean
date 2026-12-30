/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSurveyPack

@[expose] public section

/-!
# Bounded history for tasks close to an origin

A selected task of height `h` must end by `k*h`. At height `v` only
previous names with `k*h ≥ v` must be remembered. Since their paid
heights sum to at most `v`, there are at most `k` such names. This
avoids any dissection or thinning loss for the name constraints.
-/
namespace SAP.Quantitative.Trim
open Finset
variable {ι σ W : Type}

structure History (ι σ W : Type) where
  D : Survey σ W
  X : Instance ι
  test : Test ι σ
  grid : List ℚ
  k : ℕ
  roof : ℚ
  final : σ

structure Key (ι σ : Type) where
  atY : ℚ
  mark : σ
  seen : Finset ι
  deriving DecidableEq

namespace History
variable [LinearOrder ι] (H : History ι σ W) (p : Key ι σ)

def next (i : ι) (v : ℚ) (c : σ) : Key ι σ :=
  ⟨v,c,(insert i p.seen).filter (fun j => v ≤ H.k * H.X.height j)⟩

def ready (i : ι) (v : ℚ) (b c : σ) :=
  i ∉ p.seen ∧ p.atY ≤ v - H.X.height i ∧ v ≤ H.roof ∧ v ≤ H.k * H.X.height i ∧
  H.test i (v - H.X.height i) b ∧ H.test i v c

instance (i : ι) (v : ℚ) (b c : σ) : Decidable (H.ready p i v b c) := by
  unfold ready; infer_instance

structure Good (x : Piece ι W) : Prop where
  pack : H.D.Pack H.X H.test p.atY H.roof p.mark H.final x
  fresh : Disjoint p.seen x.jobs.tasks
  close : ∀ i ∈ x.jobs.tasks, x.jobs.addr i + H.X.height i ≤ H.k * H.X.height i
  listed : ∀ i ∈ x.jobs.tasks, x.jobs.addr i + H.X.height i ∈ H.grid

def add (i : ι) (v : ℚ) (x y : W) (w : Piece ι W) : Piece ι W :=
  H.D.fill ⟨H.D.join x y,⟨{i},fun _ => v - H.X.height i⟩⟩ w

variable {H p} {i : ι} {v : ℚ} {b c : σ} {x y : W} {w : Piece ι W}

theorem size (hp : p.seen.sum H.X.height ≤ p.atY) (hr : H.ready p i v b c) :
    let q := H.next p i v c
    q.seen.sum H.X.height ≤ v ∧ q.seen.card ≤ H.k := by
  let q := H.next p i v c
  have he : q.seen.sum H.X.height ≤ v := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ (insert i p.seen))
      (fun j _ _ => (H.X.pos j).le)) ?_
    rw [sum_insert hr.1]
    linarith only [hp,hr.2.1]
  refine ⟨he,?_⟩
  have hn := (sum_nonneg (s := p.seen) (fun j _ => (H.X.pos j).le)).trans hp
  have hv : 0 < v := by linarith only [hn,hr.2.1,H.X.pos i]
  have hb : ∑ _ ∈ q.seen, v ≤ ∑ j ∈ q.seen, (H.k:ℚ) * H.X.height j :=
    sum_le_sum fun _ hj => (mem_filter.mp hj).2
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hb
  have hc := (mul_le_mul_iff_left₀ hv).mp (hb.trans (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg H.k)))
  exact_mod_cast hc

theorem unused (g : H.Good (H.next p i v c) w) (j : ι) (hj : j ∈ insert i p.seen) :
    j ∉ w.jobs.tasks := by
  intro hi
  have hh : v ≤ w.jobs.addr j := (g.pack.inside j hi).1
  have he := (hh.trans (le_add_of_nonneg_right (H.X.pos j).le)).trans (g.close _ hi)
  exact disjoint_left.mp g.fresh (mem_filter.mpr ⟨hj,he⟩) hi

theorem gain (g : H.Good (H.next p i v c) w) (x y : W) :
    H.D.score H.X (H.add i v x y w) =
      H.D.pay x + H.D.pay y + H.X.profit i + H.D.score H.X w := by
  have hd : Disjoint ({i} : Finset ι) w.jobs.tasks :=
    disjoint_singleton_left.mpr (unused g i (mem_insert_self _ _))
  unfold add
  rw [Survey.score_fill _ _ (by exact hd)]
  simp [Survey.score,Instance.value,H.D.add]

theorem prepend (hr : H.ready p i v b c) (hv : v ∈ H.grid)
    (hx : H.D.Path p.atY (v-H.X.height i) p.mark b x) (hy : H.D.Path (v-H.X.height i) v b c y)
    (g : H.Good (H.next p i v c) w) :
    H.Good p (H.add i v x y w) := by
  obtain ⟨hne,hl,hu,hh,hb,hc⟩ := hr
  have hn := unused g i (mem_insert_self _ _)
  have he : v - H.X.height i + H.X.height i = v := sub_add_cancel _ _
  have hs : H.D.Pack H.X H.test p.atY v p.mark c
      ⟨H.D.join x y,⟨{i},fun _ => v-H.X.height i⟩⟩ := by
    have hu' := sub_le_self v (H.X.pos i).le
    have hm := Survey.combine (Survey.empty hx) (Survey.single hy he hb hc)
      hl hu' (disjoint_empty_left _)
    simpa [Survey.fill,Rows.join] using hm
  refine ⟨Survey.combine hs g.pack (hl.trans (sub_le_self v (H.X.pos i).le)) hu
    (disjoint_singleton_left.mpr hn),?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro j hj hm
    rcases mem_union.mp hm with he|he
    · exact hne ((mem_singleton.mp he) ▸ hj)
    · exact unused g j (mem_insert_of_mem hj) he
  · intro j hj
    change j ∈ ({i} : Finset ι) ∪ w.jobs.tasks at hj
    rcases mem_union.mp hj with h|h
    · rw [mem_singleton.mp h]
      simpa [add,Survey.fill,Rows.join] using hh
    · have hne' : j ≠ i := fun e => hn (e ▸ h)
      simpa [add,Survey.fill,Rows.join,hne'] using g.close _ h
  · intro j hj
    change j ∈ ({i} : Finset ι) ∪ w.jobs.tasks at hj
    rcases mem_union.mp hj with h|h
    · rw [mem_singleton.mp h]
      simpa [add,Survey.fill,Rows.join] using hv
    · have hne' : j ≠ i := fun e => hn (e ▸ h)
      simpa [add,Survey.fill,Rows.join,hne'] using g.listed _ h

end History
end SAP.Quantitative.Trim
