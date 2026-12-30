/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeSceneScope
public import SAP.RuntimeSceneShape

@[expose] public section

/-! # Inductive space invariant for the interval table -/
namespace SAP.Runtime
open Cells Quantitative.Saturation Quantitative.Saturation.Scene

open scoped Low
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {Ω Γ : Type 1} {R A : Type} [Code R] [Code A]
    {e : Ω → R} {D : Ω → Source} {m : Ω → ℕ}
    {J : ∀ x, Scene.Job (D x).X (m x)}


namespace Source
variable (D : Source)

def Stored (m b k : ℕ) (rs : List (Scene.Record D.Label)) :=
  rs.length ≤ b*2 ∧ ∀ t ∈ rs, t.key.v ≤ m ∧ bits (D.region t.key) ≤ b ∧
    D.Keeps m b ((k+1)*b) ((k+1)*(t.key.v-t.key.l)) t.saved

variable {D} {m b k : ℕ} {J : Scene.Job D.X m} {g : ℤ}
    {E : List (Scene.Step D.Label m)} {rs : List (Scene.Record D.Label)}

def usable (D : Source) (m b k : ℕ) (e : Scene.Step D.Label m) :=
  startTime e.src < startTime e.dst ∧
  D.Keeps m b ((k+2)*b) ((k+1)*(startTime e.dst - startTime e.src)) e.saved

theorem usable_tiles (hc : D.commonBound J b) (hs : D.scaleBound J g b)
    (ht : D.Stored m b k rs) :
    ∀ e ∈ tiles J (cutoff J.a g) (Scene.level J.a g) g rs, D.usable m b k e := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨⟨flag,f⟩,hp,rfl⟩ := List.mem_map.mp he
    have hh := hc.2.2.1 _ (List.mem_filter.mp (List.mem_product.mp hp).2).1
    refine ⟨Nat.lt_succ_self _,⟨fun _ _ => hh.trans ?_,fun _ => hc.1,?_⟩⟩
    · exact Nat.le_mul_of_pos_left _ (by omega)
    exact (D.paidValue f.names).mono (by
      change 1 ≤ (k+1)*(f.t+1-f.t)
      simp)
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp he
  have hh := hs.2.1 _ hr
  have hl := (Scene.Job.region_iff.mp hr).1
  unfold optionsFor at he
  rcases List.mem_append.mp he with he|he
  · split at he
    · obtain rfl := List.mem_singleton.mp he
      refine ⟨hl,⟨fun t hu => (hh.2.2.2 t hu).trans ?_,fun i =>
        (D.addr_bits _ i).trans hh.2.2.1,?_⟩⟩
      · exact Nat.le_mul_of_pos_left _ (by omega)
      exact (D.paidValue (J.seed r.l r.v).tasks).mono (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt hl))
    contradiction
  obtain ⟨t,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hp
  have hy := (ht.2 _ hm).2.2
  rw [(of_decide_eq_true hk).1] at hy
  refine ⟨hl,⟨?_,hy.output,hy.paid⟩⟩
  intro u hu
  refine (D.bits_restore _ _).trans ((Nat.add_le_add (hy.trace _ hu) hh.2.1).trans ?_)
  rw [Nat.succ_mul (k+1)]

theorem keepChoice (hc : D.commonBound J b) (hs : D.scaleBound J g b)
    (ht : ∀ e ∈ E, D.usable m b k e)
    {p q : Scene.Vertex D.Label} (hl : startTime p < startTime q)
    {F : Parcel D.Label} (hf : F ∈ chooseRow J g p q E) :
    D.Keeps m b ((k+2)*b) ((k+2)*(startTime q-startTime p)) F := by
  let C := catalog J g p q E
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hf
  have hv := (C.select_spec J.T J.hr J.hc).1 _ hy
  have hu := C.toTour hv.path.sequence
  have hz : D.Keeps m b ((k+2)*b) 0 (Parcel.empty D.Label) :=
    ⟨fun t h => (hc.2.1 _ h).trans (Nat.le_mul_of_pos_left _ (by omega)),
      fun _ => hc.1,⟨[],Nat.zero_le _,rfl⟩⟩
  have hk := (keepTour (k := k+1) hu hz ht).2
  apply (hk.add (a := y.placed) (hs.2.2 p q E y hy)).mono
  change (k+1)*(startTime q-startTime p)+1 ≤ (k+2)*(startTime q-startTime p)
  rw [Nat.succ_mul (k+1)]
  omega

theorem stored_next (hc : D.commonBound J b) (hs : D.scaleBound J g b)
    (ht : D.Stored m b k rs) :
    D.Stored m b (k+1) (tabulate J g rs) := by
  constructor
  · apply (List.length_filterMap_le _ _).trans
    rw [List.length_product]
    exact Nat.mul_le_mul_right _ hs.1
  intro t ht'
  obtain ⟨⟨r,z⟩,hr,he⟩ := List.mem_filterMap.mp ht'
  obtain ⟨F,hF,rfl⟩ := Option.map_eq_some_iff.mp he
  have hp := (List.mem_product.mp hr).1
  have hv := Scene.Job.region_iff.mp hp
  exact ⟨hv.2.1,(hs.2.1 _ hp).1,keepChoice hc hs (usable_tiles hc hs ht)
    (p := r.src) (q := r.dst z) hv.1 hF⟩

theorem stored_loop (hc : D.commonBound J b) (hi : k ≤ J.depth) :
    D.Stored m b k (J.loop (J.top - (k:ℤ)) k) := by
  induction k with
  | zero => simp [Stored,Scene.Job.loop]
  | succ k ih =>
    let g := J.top - ((k+1:ℕ):ℤ)
    have hg : g ∈ sweepRanks J := List.mem_map.mpr ⟨k+1,List.mem_range.mpr
      (Nat.lt_succ_of_le hi),rfl⟩
    rw [Scene.Job.loop]
    apply stored_next hc (hc.2.2.2 g hg)
    rw [show J.top - ((k+1:ℕ):ℤ)+1 = J.top - (k:ℤ) by omega]
    exact ih (by omega)

end Source
end SAP.Runtime
