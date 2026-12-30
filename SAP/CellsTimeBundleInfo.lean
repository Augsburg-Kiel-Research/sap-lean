/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsTimeBundleEdges

@[expose] public section

/-! Transition info for an expiration network, including both the reward and the new blocking times. -/
namespace SAP.Runtime
open Cells


open Bundles
variable {S F : Type}

variable {Ω Γ : Type 1} {R T A : Type} [Code R] [Code T] [Code S] [Code F] [Code A]
    {e : Ω → R} {P : Ω → BundleSheet S F}
    {i : ∀ x, (P x).D.Label} {a : ∀ x, (P x).Arc}
    {v : ∀ x, (P x).Exp} {q : ∀ x, Option (P x).α} {c : ∀ x, Fin (P x).k}
    {s : ∀ x, (P x).Node} {b : ∀ x, (P x).Edge}

theorem HasBundleArc.job (h : HasBundleArc e P b) :
    HasJob e (fun x => (P x).D) (fun x => (b x).task) := h.fst

theorem HasBundleArc.raw (h : HasBundleArc e P b) :
    HasMarkArc e (fun x => (P x).toMarkSheet) (fun x => (b x).raw) := h.snd.fst

theorem HasBundleArc.expiry (h : HasBundleArc e P b) :
    HasExpiry e (fun x => (b x).input) := h.snd.snd.fst

theorem HasBundleArc.pick (h : HasBundleArc e P b) :
    HasPick e P (fun x => (b x).bundle) := h.snd.snd.snd

theorem HasBundleArc.empty (h : HasBundleArc e P b) :
    Runs e (fun x => (b x).bundle.isNone) := by
  apply ((Scan.count h.pick).equal (.const 0)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem HasBundleArc.reward (h : HasBundleArc e P b) (hh : HasBundles e P) :
    Runs e (fun x => (P x).graph.N.reward (b x)) := by
  have hn : Runs e (fun x => (b x).bundle.isSome) :=
    h.empty.negBool.congr fun x => by simp
  exact (hh.marks.pay h.raw).add (hn.test.branch h.job.profit (.const 0))

theorem HasBundles.info (h : HasBundles e P) (hb : HasBundleArc e P b) :
    HasNetVertex e (fun x => (P x).graph) (fun x => (P x).graph.N.dst (b x)) ∧
    Runs e (fun x => (P x).graph.N.reward (b x)) ∧
    HasColumns e (fun x => (P x).graph.N.limit (b x)) ∧
    HasColumns e (fun x => (P x).graph.N.allowed (b x)) := by
  let r := read (fun x => List.finRange (P x).k) e (fun _ i => i.val)
  have hh : HasBundles r (fun u => P u.w) := h.capture
  have he : HasBundleArc r (fun u => P u.w) (fun u => b u.w) := hb.capture
  have hc : Runs r (fun u => u.item.val) := Runs.item _ _ _
  have old := he.expiry.apply (c := fun u => u.item) hc
  have lim := hh.marks.limit (c := fun u => u.item) he.raw hc
  have use := hh.takes (c := fun u => u.item) he.job he.pick hc
  have ok := hh.marks.allow (c := fun u => u.item) he.raw hc
  have first := hh.marks.board.first.apply he.job
  have last := hh.marks.board.last.apply he.job
  have hmin := ((lim.leN first).branch lim first)
  have ha := he.empty.and ok
  refine ⟨hb.raw.after.pair ?_,hb.reward h,?_,?_⟩
  · have hx : HasColumns e (fun x c =>
        ((P x).bundles.next (P x).B.T (b x).input (b x).task (b x).bundle c).val) := by
      apply h.marks.board.cols.columns
      apply (use.test.branch (last.plus (.const 1)) old).congr
      intro u
      simp only [Bundles.next]
      split <;> rfl
    exact hx
  · apply h.marks.board.cols.columns
    apply (use.test.branch hmin lim).congr
    intro u
    simp only [BundleSheet.graph,Bundles.network,Marks.network,Nat.min_def]
  · apply h.marks.board.cols.columns
    exact ha.and (old.leN first)

theorem HasBundles.net (h : HasBundles e P) :
    HasNet e (fun x => (P x).graph) := by
  refine ⟨h.marks.board.data,?_,h.vertices,?_,?_⟩
  · apply Runs.pair (.const [])
    apply (h.marks.board.cols.replicate (.const 0)).congr
    intro x
    simp [Bundles.network, expiryCode]
  · intro Γ T _ p r k i s hi hs
    exact (h.base p k).edges (i := i) (s := s) hi hs
  · intro Γ T _ p r k a ha
    exact (h.base p k).info (b := a) ha

end SAP.Runtime
