/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.TinyBase

@[expose] public section

/-! Round simultaneously in all occupied groups for the comparison.
The number of groups here is unbounded. Only the single-group theorem
in TinyBenchmark is suitable for the polynomial recursion. -/
namespace SAP.Tiny
open Finset Cells
open Quantitative.Cutoff (σ η e n)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Classes ι) (a : ℕ)

def used : Finset Place :=
  (kept P a).biUnion fun i => palette P.r a (group a (level (P.room i)))

variable {P a} {z : ι → Choice} {y : ι → ℝ} {w : ℚ} {b : Answer ι}

omit [Fintype ι] [DecidableEq ι] in
theorem within {p : Place} (hp : p ∈ used P a) : trial.right p.2 ≤ P.r := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
  exact (member.mp h).2

theorem integral (hy : P.X.Fits P.s y) (hr : 2*P.r < P.X.capacity) (ht : P.τ = σ)
    (hz : Divided P z y) (ha : a ∈ range n)
    (hb : Gap.Inside P.X (Gap.clear P.X P.H univ) w b) (hw : P.r ≤ w) :
    ∃ c, P.X.Valid c ∧ (base P z b).tasks ⊆ c.tasks ∧
      P.X.value P.H + P.X.value b.tasks + (1-9*η)*(mass*P.X.value (kept P a)) ≤
        P.X.value c.tasks := by
  let K := used P a
  have hk (i) (hi : i ∈ kept P a) : i ∈ P.S := (mem_filter.mp hi).1
  have hs : kept P a ⊆ P.s := by
    intro i hi
    have hn := (mem_filter.mp (hk i hi)).1
    exact (Classes.mem_rest (mem_filter.mp (mem_filter.mp hn).1).1).1
  have h (i) (hi : i ∈ kept P a) : ∃ d : K,
      Uses P.X y P.room i d ∧ FitsPath P z i d := by
    obtain ⟨p,hp,hf⟩ := place hy hr ht hz (hk i hi)
    have hm := listed (p := p) ha hp.pos (mem_filter.mp hi).2 hp.located hf.1
    exact ⟨⟨p,mem_biUnion.mpr ⟨i,hi,hm⟩⟩,hp,hf⟩
  obtain ⟨x,hx,hv,hp⟩ := assign (hy.restrict hs) (fun d : K => d.val)
    (fun i d => FitsPath P z i d.val) h
  obtain ⟨hbase,hval⟩ := base_valid hy hr hz hb
  have bound (d : K) := stored hr.le (within d.property)
  obtain ⟨c,hc,sub,score⟩ := hx.with_explicit
    (lo := fun d : K => lo P.X.capacity d.val)
    (by norm_num [η,e,n]) (by norm_num [η,e,n])
    (fun d => (bound d).1) (fun d => (bound d).2.1)
    (fun i j ne => apart hr.le (within i.property) (within j.property)
      (fun he => ne (Subtype.ext he))) hbase
    (fun i d hd => free hb hw hr (hk i (hp i d hd).1) (hp i d hd).2.2)
  rw [hval,hv] at score
  exact ⟨c,hc,sub,score⟩

end SAP.Tiny
