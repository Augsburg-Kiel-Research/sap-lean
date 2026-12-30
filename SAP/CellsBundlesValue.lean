/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsBundlesPermission

@[expose] public section

/-! Recover the exact reservation and its full reward from the packed route. -/
namespace SAP.Cells.Bundles

variable {ι α σ E : Type} {I : Instance ι} {m k : ℕ}
    (T : Schedule I m) (N : Network ι σ E k) (B : Bundles ι α k)
    (idle : Idle N m) (d : ι → Option α) [DecidableEq ι]

def retrieve (i : ι) : List (Arc ι α E m k) → Option α
  | [] => none
  | a::es => if i = a.task then a.bundle else retrieve i es

theorem retrieve_pack {xs : List ι} {s : σ} {es : List E} (v : Expiry m k)
    (h : N.Route xs s es) {i : ι} (hi : i ∈ xs) :
    retrieve i (B.pack T d xs es v) = d i := by
  induction xs generalizing es s v with
  | nil => contradiction
  | cons j xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [pack,retrieve]
      by_cases he : i = j
      · simp [he]
      · rw [ite_eq_right he]
        exact ih _ h.2 ((List.mem_cons.mp hi).resolve_left he)

theorem reward {xs : List ι} {s : σ} {es : List E} (v : Expiry m k)
    (hr : N.Route xs s es) (hn : xs.Nodup) :
    (B.network T N idle).rewardOf (B.pack T d xs es v) =
      N.rewardOf es + ∑ i ∈ xs.toFinset, if (d i).isSome then I.profit i else 0 := by
  induction xs generalizing es s v with
  | nil => cases es <;> first | contradiction | simp [pack,Network.rewardOf]
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
      rw [pack,List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
      change N.reward e + (if (d i).isSome then I.profit i else 0) +
        (B.network T N idle).rewardOf (B.pack T d xs es (B.next T v i (d i))) =
        N.reward e + N.rewardOf es + _
      rw [ih _ hr.2 hn]
      ring

structure Exact (es : List E) : Prop where
  menu : ∀ i, ∀ p ∈ d i, p ∈ B.choices i
  allow : ∀ i c, B.takes i (d i) c → N.permitted T i c T.ids.reverse es
  distinct : ∀ i j, i ≠ j → I.Meet i j →
    ∀ c, B.takes i (d i) c → ¬ B.takes j (d j) c

theorem exact_iff (es : List E) :
    B.Legal T N d T.ids.reverse es (fun _ => 0) ↔ B.Exact T N d es := by
  have hn := List.nodup_reverse.mpr T.nodup
  have hs : T.ids.reverse.Pairwise (fun i j => T.first i ≤ T.first j) := by
    simpa only [List.pairwise_reverse] using T.sorted
  have hall (i : ι) := List.mem_reverse.mpr (T.all i)
  constructor
  · intro h
    exact ⟨fun i => h.menu i (hall i),fun i c hc => (h.allow i (hall i) c hc).1,
      fun i j => (B.separate T d hs hn).mp h.distinct i (hall i) j (hall j)⟩
  · intro h
    exact ⟨fun _ _ _ => Nat.zero_le _,fun i _ => h.menu i,
      fun i _ c hc => ⟨h.allow i c hc,Nat.zero_le _⟩,
      (B.separate T d hs hn).mpr (fun i _ j _ => h.distinct i j)⟩

def Free (es : List E) (i : ι) (c : Fin k) : Prop :=
  N.permitted T i c T.ids.reverse es ∧ d i = none ∧
    ∀ j, B.takes j (d j) c → ¬I.Meet i j

theorem free_iff {es : List E} (hr : N.Route T.ids.reverse N.start es)
    (hd : B.Exact T N d es) (i : ι) (c : Fin k) :
    (B.network T N idle).permitted T i c T.ids.reverse
      (B.pack T d T.ids.reverse es (fun _ => 0)) = true ↔ B.Free T N d es i c := by
  have hs : T.ids.reverse.Pairwise (fun i j => T.first i ≤ T.first j) := by
    simpa only [List.pairwise_reverse] using T.sorted
  rw [B.permission T N idle d hr hs ((B.exact_iff T N d es).mpr hd)
    (List.nodup_reverse.mpr T.nodup) (List.mem_reverse.mpr (T.all i))]
  simp [Free,T.all]

variable [Fintype ι]

theorem reward_full {es : List E} (hr : N.Route T.ids.reverse N.start es) :
    (B.network T N idle).rewardOf (B.pack T d T.ids.reverse es (fun _ => 0)) =
      N.rewardOf es + I.value (assigned d) := by
  have ht : T.ids.reverse.toFinset = Finset.univ := by ext; simp [T.all]
  rw [B.reward T N idle d _ hr (List.nodup_reverse.mpr T.nodup),ht,
    Instance.value,assigned,Finset.sum_filter]

end SAP.Cells.Bundles
