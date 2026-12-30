/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedProgram

@[expose] public section

/-!
# Stability under replacement of higher runs

If both clearances are controlled by high minima, the low palette
cannot distinguish the two transitions. Otherwise the sweep's
boundary vertices must specify the clearance and its minimum.
-/
namespace SAP.Mixed.Profile
open Finset Tiny Cells Cells.Levels
open Quantitative.Cutoff (η)

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m)
    (F : Profile ι E) (r : ℚ) (hr : 2*r ≤ X.capacity) (a : ℕ) (P : Sweep ι σ E m)

theorem ordered : ((F.indices a).sort (· ≤ ·)).Pairwise (· < ·) :=
  (((F.indices a).pairwise_sort (· ≤ ·)).and
    (List.nodup_iff_pairwise_ne.mp (sort_nodup _ _))).imp
      fun h => lt_of_le_of_ne h.1 h.2

theorem same_views {xs ys : List E} {g : ℤ} (he : xs.map P.time = ys.map P.time)
    (hv : ∀ x ∈ xs, ∀ y ∈ ys, P.time x = P.time y → F.Same a g x y) :
    (rule T F r hr a g).Equiv P xs ys := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := List.map_eq_nil_iff.mp he.symm
    rw [hy]; rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨ht,he⟩ := List.cons.inj he
      have hh := hv x List.mem_cons_self y List.mem_cons_self ht
      exact congrArg₂ List.cons (view T F r hr a P ht hh)
        (ih he (fun x hx y hy => hv x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

theorem stable {g : ℤ} {gs : List ℤ} (hg : g ∈ F.indices a) (hgs : ∀ h ∈ gs, g < h)
    (hf : F.Fixed a P) :
    Stable P (rule T F r hr a g) (gs.map (rule T F r hr a)) := by
  intro s xs ys hx hy he _ ht hrx hry
  have high (es : List E) (h : Ranks (gs.map (rule T F r hr a)) es) :
      ∀ e ∈ es, High a g (F.scalar e) := by
    intro e he
    obtain ⟨l,hl,hk⟩ := h e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
    have hu' : F.rank a (F.scalar e) = u := of_decide_eq_true hk
    exact F.high_of_rank a hg ((hgs u hu).trans_eq hu'.symm)
  exact same_views T F r hr a P ht (hf g s xs ys hx hy he ht (high _ hrx) (high _ hry))

theorem coherent (hb : F.Bounded) (hf : F.Fixed a P) : Coherent P (F.program T r hr a) := by
  have hh (gs : List ℤ) (hs : gs.Pairwise (· < ·)) (hi : ∀ g ∈ gs, g ∈ F.indices a) :
      Coherent P (gs.map (rule T F r hr a)) := by
    induction gs with
    | nil => exact Coherent.nil
    | cons g gs ih =>
      obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
      refine Coherent.cons (stable T F r hr a P (hi _ List.mem_cons_self) h hf) ?_
        (ih hs (fun _ hg => hi _ (List.mem_cons_of_mem _ hg)))
      intro u hu
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      exact exclusive T F r hr a P hb (h j hj) _ List.mem_cons_self
  exact hh _ (F.ordered a) (fun _ h => (mem_sort _).mp h)

theorem ranked {es : List E} (hs : ∀ x ∈ es, F.scalar x ∈ F.slots) :
    Ranks (F.program T r hr a) es := by
  intro x hx
  exact ⟨_,mem T F r hr a (F.rank_mem a (hs x hx)),decide_eq_true rfl⟩

def table [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E] :=
  Levels.solve P η (by norm_num [η,Quantitative.Cutoff.e,Quantitative.Cutoff.n])
    (by norm_num [η,Quantitative.Cutoff.e,Quantitative.Cutoff.n]) (F.program T r hr a)

theorem table_spec [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E]
    (hb : F.Bounded) (hf : F.Fixed a P) :
    Table P (F.program T r hr a) (table T F r hr a P) η :=
  solve_spec _ _ _ _ _ (coherent T F r hr a P hb hf)

end SAP.Mixed.Profile
