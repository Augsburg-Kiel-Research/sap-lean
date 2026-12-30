/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsNetworkOutput

@[expose] public section

/-!
# Cell optimization with prescribed endpoints

An arbitrary layered graph may have dead ends. Compute all viable
states backwards and retain exactly the transitions between them.
A dummy transition makes the auxiliary network total on unreachable
states. No path from a viable start can take a dummy transition.
-/
namespace SAP.Cells

structure Diagram (ι σ E : Type) (k : ℕ) where
  start : σ
  accepts : σ → Bool
  vertices : List σ
  covered : ∀ s, s ∈ vertices
  edges : ι → σ → List E
  dst : E → σ
  limit : E → Fin k → ℕ
  allowed : E → Fin k → Bool
  reward : E → ℚ

namespace Diagram
variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (D : Diagram ι σ E k)

def Route : List ι → σ → List E → Prop
  | [],s,[] => D.accepts s
  | i::xs,s,e::es => e ∈ D.edges i s ∧ Route xs (D.dst e) es
  | _,_,_ => False

def pay (es : List E) := (es.map D.reward).sum

variable [DecidableEq σ]

def live : List ι → List σ
  | [] => D.vertices.filter D.accepts
  | i::xs =>
    let r := live xs
    D.vertices.filter fun s => (D.edges i s).any fun e => D.dst e ∈ r

theorem live_size (xs : List ι) : (D.live xs).length ≤ D.vertices.length := by
  cases xs <;> exact List.length_filter_le _ _

theorem reachable {s : σ} {xs : List ι} :
    s ∈ D.live xs ↔ ∃ es, D.Route xs s es := by
  induction xs generalizing s with
  | nil =>
    simp only [live,List.mem_filter,D.covered,true_and]
    exact ⟨fun h => ⟨[],h⟩,by rintro ⟨_|⟨e,es⟩,h⟩ <;> first | exact h | contradiction⟩
  | cons i xs ih =>
    simp only [live,List.mem_filter,List.any_eq_true,decide_eq_true_eq,D.covered,true_and,ih]
    constructor
    · rintro ⟨e,he,es,hr⟩
      exact ⟨e::es,he,hr⟩
    · rintro ⟨es,h⟩
      cases es with
      | nil => contradiction
      | cons e es => exact ⟨e,h.1,es,h.2⟩

omit [DecidableEq σ] in
theorem advance {xs : List ι} {i : ι} {s : σ} {es : List E} (h : D.Route (i::xs) s es) :
    ∃ e ∈ D.edges i s, ∃ t, es = e::t ∧ D.Route xs (D.dst e) t := by
  cases es with
  | nil => contradiction
  | cons e es => exact ⟨e,h.1,es,rfl,h.2⟩

variable [DecidableEq ι]

def nexts (i : ι) (s : σ) :=
  let v := D.live (Network.tail T i)
  (D.edges i s).filter fun e => decide (D.dst e ∈ v)

def network : Network ι σ (Option E) k where
  start := D.start
  vertices := D.vertices
  covered := D.covered
  edges i s := match D.nexts T i s with
    | [] => [none]
    | e::es => some e :: es.map some
  total i s := by split <;> exact List.cons_ne_nil _ _
  dst e := e.elim D.start D.dst
  limit e c := e.elim 0 fun a => D.limit a c
  allowed e c := e.elim false fun a => D.allowed a c
  reward e := e.elim 0 D.reward

theorem edge_bound (i : ι) (s : σ) :
    ((D.network T).edges i s).length ≤ (D.edges i s).length+1 := by
  change (match D.nexts T i s with
    | [] => [none] | e::es => some e :: es.map some).length ≤ _
  have he : (D.nexts T i s).length ≤ (D.edges i s).length := List.length_filter_le _ _
  cases h : D.nexts T i s <;> rw [h] at he <;> simp only [List.length_cons,List.length_map,
    List.length_nil] at * <;> omega

theorem edges_live {ys xs : List ι} {i : ι} {s : σ}
    (ht : ys ++ i::xs = T.ids.reverse) (hs : s ∈ D.live (i::xs)) :
    (D.network T).edges i s = (D.nexts T i s).map some := by
  obtain ⟨es,hr⟩ := D.reachable.mp hs
  obtain ⟨e,he,t,_,hh⟩ := D.advance hr
  have hm : e ∈ D.nexts T i s := by
    rw [nexts,Network.tail_eq T ht]
    exact List.mem_filter.mpr ⟨he,decide_eq_true (D.reachable.mpr ⟨t,hh⟩)⟩
  simp only [network]
  cases h : D.nexts T i s with
  | nil => exact (List.ne_nil_of_mem hm h).elim
  | cons => rfl

theorem forward {ys xs : List ι} {s : σ} {es : List E}
    (ht : ys ++ xs = T.ids.reverse) (hr : D.Route xs s es) :
    (D.network T).Route xs s (es.map some) := by
  induction xs generalizing ys s es with
  | nil => cases es <;> first | contradiction | trivial
  | cons i xs ih =>
    obtain ⟨e,he,t,rfl,hr'⟩ := D.advance hr
    rw [List.map_cons,Network.Route,D.edges_live T ht (D.reachable.mpr ⟨_,hr⟩)]
    refine ⟨List.mem_map.mpr ⟨e,?_,rfl⟩,ih (ys := ys++[i]) (by simpa using ht) hr'⟩
    rw [nexts,Network.tail_eq T ht]
    exact List.mem_filter.mpr ⟨he,decide_eq_true (D.reachable.mpr ⟨_,hr'⟩)⟩

theorem backward {ys xs : List ι} {s : σ} {es : List (Option E)}
    (ht : ys ++ xs = T.ids.reverse) (hs : s ∈ D.live xs) (hr : (D.network T).Route xs s es) :
    ∃ t, D.Route xs s t ∧ t.map some = es := by
  induction xs generalizing ys s es with
  | nil =>
    cases es with
    | nil => exact ⟨[],(List.mem_filter.mp hs).2,rfl⟩
    | cons => contradiction
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      have he := hr.1
      rw [D.edges_live T ht hs] at he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      rw [nexts,Network.tail_eq T ht] at hf
      obtain ⟨hm,hv⟩ := List.mem_filter.mp hf
      obtain ⟨t,h,rfl⟩ := ih (ys := ys++[i]) (by simpa using ht) (of_decide_eq_true hv) hr.2
      exact ⟨f::t,⟨hm,h⟩,rfl⟩

end Diagram
end SAP.Cells
