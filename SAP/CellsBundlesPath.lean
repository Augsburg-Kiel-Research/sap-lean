/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBundles

@[expose] public section

/-! Characterization of legal reservations on a fixed route. -/
namespace SAP.Cells.Bundles

variable {ι α σ E : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (N : Network ι σ E k) (B : Bundles ι α k)
    (idle : Idle N m) (d : ι → Option α)

def pack : List ι → List E → Expiry m k → List (Arc ι α E m k)
  | i::xs,e::es,v => ⟨i,e,v,d i⟩ :: pack xs es (B.next T v i (d i))
  | _,_,_ => []

theorem pack_congr {f : ι → Option α} {xs : List ι} (h : ∀ i ∈ xs, d i = f i)
    (es : List E) (v : Expiry m k) : B.pack T d xs es v = B.pack T f xs es v := by
  induction xs generalizing es v with
  | nil => cases es <;> rfl
  | cons i xs ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      have he := h i List.mem_cons_self
      rw [pack,pack,he,ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)]

variable [DecidableEq ι]

theorem unpack {xs : List ι} {es : List (Arc ι α E m k)} {s : σ} {v : Expiry m k}
    (hn : xs.Nodup) (hr : (B.network T N idle).Route xs (s,v) es) :
    N.Route xs s (es.map Arc.raw) ∧
      ∃ f, B.pack T f xs (es.map Arc.raw) v = es := by
  induction xs generalizing es s v with
  | nil =>
    cases es with
    | nil => exact ⟨trivial,fun _ => none,rfl⟩
    | cons => contradiction
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons a es =>
      obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
      obtain ⟨ht,hv,he,_⟩ := (B.edge T N idle).mp hr.1
      obtain ⟨h,f,hf⟩ := ih (s := N.dst a.raw) (v := B.next T a.input a.task a.bundle) hn hr.2
      let g := Function.update f i a.bundle
      have heq : ∀ j ∈ xs, f j = g j := fun j hj => by
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [g,hji]
      refine ⟨⟨he,h⟩,g,?_⟩
      rw [List.map_cons,pack,show g i = a.bundle by simp [g],
        ← B.pack_congr T f heq,← ht,← hv,hf]

structure Legal (xs : List ι) (es : List E) (v : Expiry m k) : Prop where
  input : ∀ e ∈ es, ∀ c, (v c).val ≤ N.limit e c
  menu : ∀ i ∈ xs, ∀ p ∈ d i, p ∈ B.choices i
  allow : ∀ i ∈ xs, ∀ c, B.takes i (d i) c →
    N.permitted T i c xs es ∧ (v c).val ≤ T.first i
  distinct : xs.Pairwise fun i j =>
    ∀ c, B.takes i (d i) c → B.takes j (d j) c → T.last i < T.first j

theorem legal_cons {i : ι} {xs : List ι} {e : E} {es : List E} {v : Expiry m k}
    (hn : i ∉ xs) :
    B.Legal T N d (i::xs) (e::es) v ↔
      (∀ p ∈ d i, p ∈ B.choices i) ∧ B.test T N v i e (d i) ∧
      B.Legal T N d xs es (B.next T v i (d i)) := by
  have hp (j : ι) (hj : j ∈ xs) (c : Fin k) :
      N.permitted T j c (i::xs) (e::es) = N.permitted T j c xs es := by
    have ne : j ≠ i := fun h => hn (h ▸ hj)
    rw [Network.permitted,ite_eq_right ne]
  constructor
  · intro h
    obtain ⟨hi,hp'⟩ := List.pairwise_cons.mp h.distinct
    have ha (c) (hc : B.takes i (d i) c) := h.allow i List.mem_cons_self c hc
    have hv (c) (hc : B.takes i (d i) c) := (ha c hc).2
    refine ⟨h.menu i List.mem_cons_self,⟨h.input e List.mem_cons_self,?_⟩,
      ⟨?_,fun j hj => h.menu j (List.mem_cons_of_mem _ hj),?_,hp'⟩⟩
    · exact fun c hc => ⟨((N.permitted_head T).mp (ha c hc).1).1,hv c hc⟩
    · intro f hf c
      exact (B.next_le T v i _ hv c _).mpr ⟨h.input f (List.mem_cons_of_mem _ hf) _,
        fun hc => ((N.permitted_head T).mp (ha c hc).1).2 f hf⟩
    · intro j hj c hc
      obtain ⟨ha,hv'⟩ := h.allow j (List.mem_cons_of_mem _ hj) c hc
      exact ⟨(hp j hj c) ▸ ha,(B.next_le T v i _ hv c _).mpr
        ⟨hv',fun ht => hi j hj c ht hc⟩⟩
  · rintro ⟨hm,ht,h⟩
    have hv (c) (hc : B.takes i (d i) c) := (ht.2 c hc).2
    have hs (j) (hj : j ∈ xs) (c) (hc : B.takes j (d j) c) :=
      (B.next_le T v i _ hv c _).mp (h.allow j hj c hc).2
    constructor
    · intro f hf c
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ht.1 c
      · exact ((B.next_le T v i _ hv c _).mp (h.input f hf c)).1
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hm
      · exact h.menu j hj
    · intro j hj c hc
      rcases List.mem_cons.mp hj with he|hj
      · subst j
        refine ⟨(N.permitted_head T).mpr ⟨(ht.2 c hc).1,?_⟩,hv c hc⟩
        exact fun f hf => ((B.next_le T v i _ hv c _).mp (h.input f hf c)).2 hc
      · rw [hp j hj c]
        exact ⟨(h.allow j hj c hc).1,(hs j hj c hc).1⟩
    · exact List.pairwise_cons.mpr ⟨fun j hj c hi hc => (hs j hj c hc).2 hi,h.distinct⟩

theorem route {xs : List ι} {es : List E} {s : σ} {v : Expiry m k}
    (hn : xs.Nodup) (hr : N.Route xs s es) :
    (B.network T N idle).Route xs (s,v) (B.pack T d xs es v) ↔ B.Legal T N d xs es v := by
  induction xs generalizing es s v with
  | nil =>
    cases es with
    | nil => exact ⟨fun _ => ⟨by simp,by simp,by simp,by simp⟩,fun _ => trivial⟩
    | cons => contradiction
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
      rw [pack,Network.Route,B.edge,B.legal_cons T N d hi]
      change (i = i ∧ v = v ∧ e ∈ N.edges i s ∧ _) ∧
          (B.network T N idle).Route xs (N.dst e,B.next T v i (d i)) _ ↔ _
      rw [ih hn hr.2]
      simp only [hr.1,true_and,and_assoc]

end SAP.Cells.Bundles
