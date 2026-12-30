/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSlotLoad
public import SAP.CellsWitness

@[expose] public section

/-!
# A slot sweep with simultaneous arrivals

All original starts at a given slot precede its single transition.
The transition carries the permissions and the witness bits for the
whole slot, including every task just started. Thus a decision on a
task need not remember the order in which tied starts were visited.
-/
namespace SAP.Cells
open Quantitative.Path.Slots

structure SlotGraph (ι σ E : Type) (m k q : ℕ) where
  start : σ
  accepts : σ → Bool
  vertices : List σ
  covered : ∀ s, s ∈ vertices
  edges : Fin m → σ → List E
  time : E → Fin m
  timestamp : ∀ t s, ∀ e ∈ edges t s, time e = t
  dst : E → σ
  allow : ι → Fin k → Bool
  offer : E → Fin k → Bool
  witness : E → Fin q → Bool
  reward : E → ℚ

namespace SlotGraph
variable {ι σ E : Type} {X : Instance ι} {m k q : ℕ}
    (T : Schedule X m) (P : SlotGraph ι σ E m k q)

def key (a : Label ι m) :=
  Sum.elim (fun i => 2*T.first i) (fun t : Fin m => 2*t.val+1) (ofLex a)

def stages := (ids T).mergeSort fun a b => decide (key T a ≤ key T b)

theorem ordered : (stages T).Pairwise (fun i j => key T i ≤ key T j) := by
  let le := fun i j => decide (key T i ≤ key T j)
  have ht : ∀ i j k, le i j → le j k → le i k :=
    fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
  have hc : ∀ i j, (le i j || le j i) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  exact (List.pairwise_mergeSort ht hc (ids T)).imp fun e => of_decide_eq_true e

def schedule : Schedule (data T) m where
  first := first T
  last := last T
  length := length T
  ends := ends T
  starts := (clock T).starts
  ids := (stages T).reverse
  nodup := List.nodup_reverse.mpr ((List.mergeSort_perm _ _).nodup_iff.mpr (nodup T))
  all i := List.mem_reverse.mpr (List.mem_mergeSort.mpr (all T i))
  sorted := by
    apply List.pairwise_reverse.mpr
    apply (ordered T).imp
    intro i j h
    rcases Quantitative.Path.Slots.cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      rcases Quantitative.Path.Slots.cases j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
      simp [key,first,orig,point] at h ⊢ <;> omega

theorem schedule_stages : (schedule T).ids.reverse = stages T := List.reverse_reverse _

def date (i : Label ι m) := Sum.elim (fun _ => none) some (ofLex i)

theorem dates : (stages T).filterMap date = List.finRange m := by
  have hp := List.Perm.filterMap date (List.mergeSort_perm (ids T)
    (fun a b => decide (key T a ≤ key T b)))
  have he : (ids T).filterMap date = List.finRange m := by
    rw [ids,List.filterMap_append,List.filterMap_map,List.filterMap_map]
    change (T.ids.filterMap (fun _ => none)) ++ (List.finRange m).filterMap some = _
    simp
  rw [he] at hp
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) ?_
    ((List.sortedLT_finRange m).pairwise.imp fun h => le_of_lt h) hp
  apply List.pairwise_filterMap.mpr
  apply (ordered T).imp
  intro i j h x hx y hy
  rcases Quantitative.Path.Slots.cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · contradiction
  rcases Quantitative.Path.Slots.cases j with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · contradiction
  obtain rfl := Option.some.inj (show some i = some x from hx)
  obtain rfl := Option.some.inj (show some j = some y from hy)
  change 2*i.val+1 ≤ 2*j.val+1 at h
  omega

abbrev Arc (ι σ E : Type) := (ι × σ) ⊕ E

def diagram : Diagram (Label ι m) σ (Arc ι σ E) k where
  start := P.start
  accepts := P.accepts
  vertices := P.vertices
  covered := P.covered
  edges a s := Sum.elim (fun i => [Sum.inl (i,s)]) (fun t => (P.edges t s).map Sum.inr) (ofLex a)
  dst := Sum.elim Prod.snd P.dst
  limit a c := Sum.elim (fun _ => m) (fun e => if P.offer e c then m else (P.time e).val) a
  allowed a c := Sum.elim (fun v => P.allow v.1 c) (fun _ => false) a
  reward := Sum.elim (fun _ => 0) P.reward

def flags (a : Arc ι σ E) (j : Fin q) := Sum.elim (fun _ => false) (fun e => P.witness e j) a

def read (es : List (Arc ι σ E)) := es.filterMap Sum.getRight?

def Route : List (Fin m) → σ → List E → Prop
  | [],s,[] => P.accepts s
  | t::ts,s,e::es => e ∈ P.edges t s ∧ Route ts (P.dst e) es
  | _,_,_ => False

def pay (es : List E) := (es.map P.reward).sum

theorem pay_read (es : List (Arc ι σ E)) : P.diagram.pay es = P.pay (read es) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    cases a <;> simp [Diagram.pay,diagram,read,pay] at ih ⊢ <;> exact ih

theorem arriving {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ} {i : ι}
    (h : P.diagram.Route (orig i::xs) s es) :
    ∃ ys, es = Sum.inl (i,s)::ys ∧ P.diagram.Route xs s ys := by
  obtain ⟨e,he,ys,rfl,hr⟩ := P.diagram.advance h
  obtain rfl := List.mem_singleton.mp (show e ∈ [Sum.inl (i,s)] from he)
  exact ⟨ys,rfl,hr⟩

theorem tick {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ} {t : Fin m}
    (h : P.diagram.Route (point t::xs) s es) :
    ∃ e ∈ P.edges t s, ∃ ys, es = Sum.inr e::ys ∧ P.diagram.Route xs (P.dst e) ys := by
  obtain ⟨e,he,ys,rfl,hr⟩ := P.diagram.advance h
  obtain ⟨e',h',rfl⟩ := List.mem_map.mp (show e ∈ (P.edges t s).map Sum.inr from he)
  exact ⟨e',h',ys,rfl,hr⟩

theorem decode {xs : List (Label ι m)} {es : List (Arc ι σ E)} {s : σ}
    (h : P.diagram.Route xs s es) : P.Route (xs.filterMap date) s (read es) := by
  induction xs generalizing es s with
  | nil => cases es <;> first | contradiction | exact h
  | cons a xs ih =>
    rcases Quantitative.Path.Slots.cases a with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · obtain ⟨ys,rfl,hr⟩ := P.arriving h
      exact ih (es := ys) hr
    · obtain ⟨e,he,ys,rfl,hr⟩ := P.tick h
      exact ⟨he,ih hr⟩

theorem encode {xs : List (Label ι m)} {es : List E} {s : σ}
    (h : P.Route (xs.filterMap date) s es) :
    ∃ ys, P.diagram.Route xs s ys ∧ read ys = es := by
  induction xs generalizing es s with
  | nil => cases es <;> first | contradiction | exact ⟨[],h,rfl⟩
  | cons a xs ih =>
    rcases Quantitative.Path.Slots.cases a with ⟨i,rfl⟩ | ⟨t,rfl⟩
    · obtain ⟨ys,hr,rfl⟩ := ih (s := s) (es := es) h
      exact ⟨Sum.inl (i,s)::ys,⟨List.mem_singleton_self _,hr⟩,rfl⟩
    · change P.Route (t::xs.filterMap date) s es at h
      cases es with
      | nil => contradiction
      | cons e es =>
        obtain ⟨ys,hr,rfl⟩ := ih h.2
        exact ⟨Sum.inr e::ys,⟨List.mem_map.mpr ⟨e,h.1,rfl⟩,hr⟩,rfl⟩

end SlotGraph
end SAP.Cells
