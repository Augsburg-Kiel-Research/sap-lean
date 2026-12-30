/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeCheck

@[expose] public section

/-! # Encoded size of every prefix table of the explicit sweep -/
namespace SAP.Runtime
open DSA.Sweep Explicit

abbrev FrontierRow := List (List ℕ)

def rowSize (n m g q : ℕ) :=
  (1 + n*(g+1))^q * (2*(m*(2*g+1))+1)

def traceSize (n m g q : ℕ) :=
  (n+1)*(2*rowSize n m g q+1)

namespace Source

variable (D : Source) (G : List ℚ) (ok : D.Label → ℚ → Bool)

def states (seen future : List D.Label) :=
  Sweep.dp (pay D.X) (touches D.X.Meet) (check D.X G ok) G.length seen future

def stored (seen future : List D.Label) : FrontierRow :=
  (D.states G ok seen future).map D.tab

def trace : List D.Label → List D.Label → List FrontierRow
  | [],xs => [D.stored G ok [] xs]
  | i::us,xs => D.stored G ok (i::us) xs :: trace us (i::xs)

theorem trace_length (seen future : List D.Label) :
    (D.trace G ok seen future).length = seen.length + 1 := by
  induction seen generalizing future <;> simp [trace, *]

theorem trace_head (seen future : List D.Label) :
    (D.trace G ok seen future).headD [] = D.stored G ok seen future := by
  cases seen <;> rfl

variable {D G ok} {ids seen future : List D.Label} {q : ℕ}

theorem state_bound {v : D.Label → ℕ} (h : v ∈ D.states G ok seen future)
    (j : D.Label) : v j ≤ G.length := by
  induction seen generalizing future v with
  | nil =>
    simp [states,Sweep.dp] at h
    simp [h]
  | cons i l ih =>
    rw [states,Sweep.dp] at h
    have hm := List.mem_mergeSort.mp ((merge_sublist _ _).subset h)
    obtain ⟨z,hz,⟨b,hb,rfl⟩,_⟩ := mem_steps.mp hm
    unfold put
    split
    · exact hb
    · exact ih hz

theorem stored_size (hn : ids.Nodup) (hs : D.X.arrivals ids = seen.reverse ++ future)
    (hb : ∀ i ∈ ids, ∀ b, ok i b → D.X.capacity ≤ q * D.X.height i) :
    bits (D.stored G ok seen future) ≤ rowSize ids.length D.ids.length G.length q := by
  have sub : seen ⊆ ids := by
    intro i hi
    apply D.X.mem_arrivals.mp
    rw [hs]
    exact List.mem_append_left _ (List.mem_reverse.mpr hi)
  have hc : (D.states G ok seen future).length ≤ (1+ids.length*(G.length+1))^q :=
    Sweep.sparse (localTest D.X G ok) sub (frontier_count D.X G ok hn hs hb)
  refine bits_map hc fun v hv => bits_map le_rfl fun i _ => ?_
  rw [bits_nat]
  exact state_bound hv i

theorem trace_size (hn : ids.Nodup) (hs : D.X.arrivals ids = seen.reverse ++ future)
    (hb : ∀ i ∈ ids, ∀ b, ok i b → D.X.capacity ≤ q * D.X.height i) :
    bits (D.trace G ok seen future) ≤ traceSize ids.length D.ids.length G.length q := by
  refine bits_list ?_ ?_
  · rw [trace_length]
    have eq := (D.X.arrivals_perm ids).length_eq
    rw [hs,List.length_append,List.length_reverse] at eq
    omega
  · intro r hr
    induction seen generalizing future with
    | nil =>
      rw [trace,List.mem_singleton] at hr
      subst r
      exact stored_size hn hs hb
    | cons i l ih =>
      rw [trace,List.mem_cons] at hr
      rcases hr with rfl | h
      · exact stored_size hn hs hb
      · exact ih (by simpa using hs : D.X.arrivals ids = l.reverse ++ i::future) h

end Source
end SAP.Runtime
