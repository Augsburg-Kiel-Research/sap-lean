/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeHistoryTable

@[expose] public section

/-!
# Exact optimization subject to the distance bound

The grid and the number `k` are parameters. The only history
needed at a boundary is the previous set of still-eligible names.
-/
namespace SAP.Quantitative.Trim.History
open Finset
variable {ι σ W : Type} [LinearOrder ι] [Fintype ι] [DecidableEq σ]
    {H : History ι σ W} {p : Key ι σ} {w : Piece ι W} {n : ℕ}

theorem mem_table : (p,w) ∈ H.table (n+1) ↔
    p ∈ H.keys ∧ w ∈ (H.options p (H.table n)).argmax (H.D.score H.X) := by
  simp [table,Option.mem_def]

theorem table_spec (h : (p,w) ∈ H.table n) : H.Good p w := by
  induction n generalizing p w with
  | zero => simp [table] at h
  | succ n ih =>
    rcases List.mem_append.mp (List.argmax_mem (mem_table.mp h).2) with g|g
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp g
      exact ⟨Survey.empty (H.D.valid hx),disjoint_empty_right _,by simp,by simp⟩
    · obtain ⟨i,v,b,c,x,y,z,hv,hr,hx,hy,hz,rfl⟩ := mem_more.mp g
      exact prepend hr hv (H.D.valid hx) (H.D.valid hy) (ih hz)

theorem best (hp : p ∈ H.keys) (hw : w ∈ H.options p (H.table n)) :
    ∃ z, (p,z) ∈ H.table (n+1) ∧ H.D.score H.X w ≤ H.D.score H.X z := by
  cases h : (H.options p (H.table n)).argmax (H.D.score H.X) with
  | none => exact (List.ne_nil_of_mem hw (List.argmax_eq_none.mp h)).elim
  | some z => exact ⟨z,mem_table.mpr ⟨hp,h⟩,List.le_of_mem_argmax hw h⟩

omit [DecidableEq σ] in
theorem key (hl : p.atY ∈ H.grid) (hm : p.mark ∈ H.D.states) (hk : p.seen.card ≤ H.k) :
    p ∈ H.keys :=
  List.mem_flatMap.mpr ⟨_,hl,List.mem_flatMap.mpr ⟨_,hm,List.mem_map.mpr
    ⟨p.seen,Tile.guesses_mem hk,rfl⟩⟩⟩

theorem table_bound (g : H.Good p w) (hs : H.D.short w.route)
    (hp : p ∈ H.keys) (hl : p.seen.sum H.X.height ≤ p.atY) (hn : w.jobs.tasks.card < n) :
    ∃ z, (p,z) ∈ H.table n ∧ H.D.score H.X w ≤ H.D.score H.X z := by
  induction n generalizing p w with
  | zero => omega
  | succ n ih =>
    by_cases ne : w.jobs.tasks.Nonempty
    · obtain ⟨i,v,b,c,x,y,z,hv,hr,hx,hy,hz,hshort,hn',hg⟩ := peel g hs ne
      obtain ⟨hl',hk⟩ := size hl hr
      have hh : H.next p i v c ∈ H.keys := key hv (H.D.last (H.D.valid hy)).1 hk
      obtain ⟨u,hu,hu'⟩ := ih hz hshort hh hl' (by omega)
      have hm : H.add i v x y u ∈ H.more p (H.table n) :=
        mem_more.mpr ⟨i,v,b,c,x,y,u,hv,hr,hx,hy,hu,rfl⟩
      obtain ⟨r,h₁,h₂⟩ := best hp (List.mem_append.mpr (Or.inr hm))
      rw [gain (table_spec hu)] at h₂
      exact ⟨r,h₁,hg.trans ((add_le_add_right hu' _).trans h₂)⟩
    · obtain ⟨x,hx,he⟩ := H.D.realize g.pack.path hs
      have hm : (⟨x,⟨∅,fun _ => 0⟩⟩ : Piece ι W) ∈ H.stop p := List.mem_map.mpr ⟨_,hx,rfl⟩
      obtain ⟨r,h₁,h₂⟩ := best (n := n) hp (List.mem_append.mpr (Or.inl hm))
      refine ⟨r,h₁,le_trans ?_ h₂⟩
      simp only [Survey.score,not_nonempty_iff_eq_empty.mp ne]
      exact add_le_add_left he _

def solve (H : History ι σ W) (a : σ) :=
  ((H.table (Fintype.card ι+1)).filter (fun x => decide (x.1 = ⟨0,a,∅⟩))).map Prod.snd

theorem solve_spec {a : σ} (h : w ∈ H.solve a) : H.Good ⟨0,a,∅⟩ w := by
  obtain ⟨⟨p,z⟩,hm,hz⟩ := List.mem_map.mp h
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hm
  have he : p = ⟨0,a,∅⟩ := of_decide_eq_true hp
  change z = w at hz
  subst p w
  exact table_spec hm

theorem solve_bound {a : σ} (h : H.Good ⟨0,a,∅⟩ w) (hs : H.D.short w.route)
    (hg : 0 ∈ H.grid) :
    ∃ z ∈ H.solve a, H.D.score H.X w ≤ H.D.score H.X z := by
  have hp : (⟨0,a,∅⟩ : Key ι σ) ∈ H.keys := key hg (H.D.first h.pack.path).1 (by simp)
  obtain ⟨z,hz,hg'⟩ := table_bound h hs hp (by simp)
    (Nat.lt_succ_of_le (card_le_univ w.jobs.tasks))
  exact ⟨z,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hz,decide_eq_true rfl⟩,rfl⟩,hg'⟩

end SAP.Quantitative.Trim.History
