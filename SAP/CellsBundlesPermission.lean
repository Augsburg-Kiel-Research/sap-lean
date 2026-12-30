/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBundlesPath

@[expose] public section

/-! Exact compatibility between cell tasks and earlier or later bundles.
No constraint depends on ordering tied starts. -/
namespace SAP.Cells.Bundles

variable {ι α σ E : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (N : Network ι σ E k) (B : Bundles ι α k)
    (idle : Idle N m) (d : ι → Option α)

theorem later {i j : ι} (h : T.first i ≤ T.first j) :
    T.last i < T.first j ↔ ¬ I.Meet i j := by
  constructor
  · intro ht hm
    rcases le_total (I.start i) (I.start j) with hi|hj
    · exact (not_lt_of_ge ((T.starts _ _).mpr ⟨hi,hm.2⟩).2) ht
    · exact (not_lt_of_ge (((T.starts _ _).mpr ⟨hj,hm.1⟩).1.trans (T.length _))) ht
  · intro hn
    apply lt_of_not_ge
    intro ht
    have ha := (T.starts _ _).mp ⟨h,ht⟩
    exact hn ⟨ha.1.trans_lt (I.valid _),ha.2⟩

theorem limits {i : ι} {c : Fin k} {xs : List ι} {s : σ} {es : List E} (v : Expiry m k)
    (hr : N.Route xs s es) (ht : ∀ j ∈ xs, T.first i ≤ T.first j) :
    (∀ a ∈ B.pack T d xs es v, T.last i < (B.network T N idle).limit a c) ↔
      (∀ e ∈ es, T.last i < N.limit e c) ∧
        ∀ j ∈ xs, B.takes j (d j) c → ¬I.Meet i j := by
  induction xs generalizing es s v with
  | nil => cases es <;> first | contradiction | simp [pack]
  | cons j xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [pack,List.forall_mem_cons,ih _ hr.2 (fun _ hj => ht _ (List.mem_cons_of_mem _ hj))]
      simp only [B.limit,later T (ht j List.mem_cons_self),List.forall_mem_cons]
      tauto

variable [DecidableEq ι]

theorem permission {i : ι} {c : Fin k} {xs : List ι} {s : σ} {es : List E} {v : Expiry m k}
    (hr : N.Route xs s es) (hs : xs.Pairwise (fun i j => T.first i ≤ T.first j))
    (hl : B.Legal T N d xs es v) (hn : xs.Nodup) (hi : i ∈ xs) :
    (B.network T N idle).permitted T i c xs (B.pack T d xs es v) = true ↔
      N.permitted T i c xs es ∧ (v c).val ≤ T.first i ∧ d i = none ∧
        ∀ j ∈ xs, B.takes j (d j) c → ¬I.Meet i j := by
  induction xs generalizing es s v with
  | nil => contradiction
  | cons j xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
      obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
      obtain ⟨_,ha,hl⟩ := (B.legal_cons T N d hj).mp hl
      rw [pack]
      by_cases h : i = j
      · subst j
        rw [Network.permitted_head,Network.permitted_head,
          B.limits T N idle d _ hr.2 ht,List.forall_mem_cons]
        cases d i <;> simp [network,takes]
        tauto
      · have hi' := (List.mem_cons.mp hi).resolve_left h
        have hv (c) (hc : B.takes j (d j) c) := (ha.2 c hc).2
        have hm : T.last j < T.first i ↔ ¬I.Meet i j := by
          rw [later T (ht i hi')]
          exact not_congr ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
        rw [Network.permitted,ite_eq_right h,Network.permitted,ite_eq_right h,
          ih hr.2 hs hl hn hi',B.next_le T v j _ hv,hm,List.forall_mem_cons]
        tauto

omit [DecidableEq ι] in
theorem separate {xs : List ι}
    (hs : xs.Pairwise (fun i j => T.first i ≤ T.first j)) (hn : xs.Nodup) :
    (xs.Pairwise fun i j =>
      ∀ c, B.takes i (d i) c → B.takes j (d j) c → T.last i < T.first j) ↔
    ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → I.Meet i j →
      ∀ c, B.takes i (d i) c → ¬ B.takes j (d j) c := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [List.pairwise_cons,ih hs hn]
    constructor
    · rintro ⟨h,h'⟩ j hj l hl hne hm c hj' hl'
      rcases List.mem_cons.mp hj with rfl|hj₂ <;>
        rcases List.mem_cons.mp hl with rfl|hl
      · exact hne rfl
      · exact (later T (ht l hl)).mp (h l hl c hj' hl') hm
      · exact (later T (ht j hj₂)).mp (h j hj₂ c hl' hj') ⟨hm.2,hm.1⟩
      · exact h' j hj₂ l hl hne hm c hj' hl'
    · intro h
      constructor
      · intro j hj c h₁ h₂
        exact (later T (ht j hj)).mpr fun hm => h i List.mem_cons_self j
          (List.mem_cons_of_mem _ hj) (fun e => hi (e ▸ hj)) hm c h₁ h₂
      · exact fun j hj l hl => h _ (List.mem_cons_of_mem _ hj) _ (List.mem_cons_of_mem _ hl)

end SAP.Cells.Bundles
