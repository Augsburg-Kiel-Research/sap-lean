/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsNetwork

@[expose] public section

/-! A completed play gives an actual chronological route and exact
permission tests for the entire lifetime of every accepted label. -/
namespace SAP.Cells.Network
open Fixed.Config

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ} (T : Schedule I m)
    (N : Network ι σ E k) [DecidableEq ι]

def permitted (i : ι) (c : Fin k) : List ι → List E → Bool
  | j::xs,e::es =>
    if i = j then N.allowed e c && es.all fun f => decide (T.last i < N.limit f c)
    else permitted i c xs es
  | _,_ => false

theorem permitted_head {i : ι} {c : Fin k} {e : E} {xs : List ι} {es : List E} :
    N.permitted T i c (i::xs) (e::es) = true ↔
      N.allowed e c = true ∧ ∀ f ∈ es, T.last i < N.limit f c := by
  simp [permitted]

theorem permitted_after {i : ι} {c : Fin k} {ys xs : List ι} {ds es : List E}
    (hi : i ∉ ys) (hd : ds.length = ys.length) :
    N.permitted T i c (ys++xs) (ds++es) = N.permitted T i c xs es := by
  induction ys generalizing ds with
  | nil => simp at hd; simp [hd]
  | cons j ys ih =>
    cases ds with
    | nil => simp at hd
    | cons d ds =>
      have h : i ≠ j := fun e => hi (List.mem_cons.mpr (.inl e))
      simp only [List.cons_append,permitted,ite_eq_right h]
      exact ih (fun h => hi (List.mem_cons_of_mem _ h)) (Nat.succ.inj hd)

variable [DecidableEq σ]

abbrev Walk (ι E : Type) (k : ℕ) := Graph.W ι (E × ℚ) k

def raw (w : Walk ι E k) := w.1.reverse.map Prod.fst

structure Replay (w : Walk ι E k) (v : σ) (xs : List ι) (es : List E) : Prop where
  route : N.Route T.ids.reverse N.start (raw w ++ es)
  allow : ∀ p ∈ w.2, N.permitted T p.1 p.2 T.ids.reverse (raw w ++ es)
  balance : N.rewardOf (raw w) + (N.graph T).lossOf w.1 + N.value xs v =
    N.value T.ids.reverse N.start

theorem replay_step {seen xs : List ι} {v : σ} {i : ι} {a : E × ℚ} {ds : List (E × ℚ)}
    {h : History ι k} {es : List E} (hs : seen.reverse ++ i::xs = T.ids.reverse)
    (ha : a ∈ (N.graph T).edges i v)
    (prev : N.Replay T (ds,h) v (i::xs) (a.1::es)) :
    N.Replay T (a::ds,h) (N.dst a.1) xs es := by
  constructor
  · simpa only [raw,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append] using prev.route
  · simpa only [raw,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append] using prev.allow
  · have hb := prev.balance
    have hc := (N.edge T hs ha).2
    simp only [raw,rewardOf,Graph.lossOf,List.reverse_cons,List.map_append,List.map_nil,
      List.map_cons,List.sum_append,List.sum_nil,List.sum_cons] at hb ⊢
    linarith

theorem replay {C : Fixed.Config I m k} (hT : C.T = T)
    {seen : List ι} {v : σ} {w : Walk ι E k}
    (hp : Graph.Prefix C (N.graph T) seen v w) (xs : List ι)
    (hs : seen.reverse ++ xs = T.ids.reverse) (es : List E)
    (hr : N.Route xs v es)
    (hf : ∀ p ∈ w.2, ∀ e ∈ es, T.last p.1 < N.limit e p.2) :
    N.Replay T w v xs es := by
  induction hp generalizing xs es with
  | beginPath =>
    simp only [List.reverse_nil,List.nil_append] at hs
    subst xs
    exact ⟨hr,by simp,by simp [raw,rewardOf,Graph.lossOf,graph]⟩
  | @skip seen v ds h i a old edge free ih =>
    have hs' : seen.reverse ++ i::xs = T.ids.reverse := by simpa using hs
    refine N.replay_step T hs' edge (ih _ hs' (a.1::es)
      ⟨(N.edge T hs' edge).1,hr⟩ ?_)
    intro p hp f hmem
    rcases List.mem_cons.mp hmem with rfl|hmem
    · rw [← hT]; exact free p hp
    · exact hf p hp f hmem
  | @take seen v ds h i a c old edge free yes ih =>
    have hs' : seen.reverse ++ i::xs = T.ids.reverse := by simpa using hs
    have hf' (p : Pick ι k) (hp : p ∈ h) (f : E) (hm : f ∈ a.1::es) :
        T.last p.1 < N.limit f p.2 := by
      rcases List.mem_cons.mp hm with rfl|hm
      · rw [← hT]; exact free p hp
      · exact hf p (List.mem_cons_of_mem _ hp) f hm
    have prev := ih _ hs' (a.1::es) ⟨(N.edge T hs' edge).1,hr⟩ hf'
    have r := N.replay_step T hs' edge prev
    refine ⟨r.route,?_,r.balance⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · have hlen : (raw (ds,h)).length = seen.reverse.length := by
        have h := prev.route.length
        rw [← hs',List.length_append,List.length_append,List.length_cons,List.length_cons,
          hr.length] at h
        exact Nat.add_right_cancel h
      have hn := List.nodup_reverse.mpr T.nodup
      rw [← hs'] at hn
      have hi : i ∉ seen.reverse := fun h =>
        (List.nodup_append.mp hn).2.2 i h i List.mem_cons_self rfl
      have ht := (N.permitted_head T (i := i) (c := c) (xs := xs) (e := a.1) (es := es)).mpr
        ⟨yes,hf (i,c) List.mem_cons_self⟩
      rw [← N.permitted_after T hi hlen,hs'] at ht
      simpa only [raw,List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
        List.singleton_append] using ht
    · exact r.allow p hp

theorem completed [Fintype ι] {C : Fixed.Config I m k} {w : Walk ι E k}
    (hp : Graph.ok C (N.graph C.T) w) :
    N.Route C.T.ids.reverse N.start (raw w) ∧
    (∀ p ∈ w.2, N.permitted C.T p.1 p.2 C.T.ids.reverse (raw w)) ∧
    N.rewardOf (raw w) + (N.graph C.T).lossOf w.1 = N.value C.T.ids.reverse N.start := by
  obtain ⟨v,hv⟩ := hp.2
  obtain ⟨hr,ha,hv'⟩ := N.replay C.T rfl hv [] (by simp) [] trivial (by simp)
  have he : N.value [] v = 0 := rfl
  rw [he,add_zero] at hv'
  exact ⟨by simpa using hr,by simpa using ha,hv'⟩

end SAP.Cells.Network
