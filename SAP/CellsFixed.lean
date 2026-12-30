/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsOutcome

@[expose] public section

/-!
# The cell game on a fixed path

The path's start and availability constraints are folded into the
allowed task and cell pairs. A state consists of the compressed
records or a failure flag. No accepted labels occur in these states.
-/

namespace SAP.Cells.Fixed

open Game Planner Trace Finset

structure Config {ι : Type} (I : Instance ι) (m k : ℕ) where
  T : Schedule I m
  η : ℚ
  P : ℚ
  N : ℕ
  width : Fin k → ℚ
  permit : ι → Fin k → Bool
  positive : ∀ c, 0 < width c
  accuracy : 0 < η
  upper : η ≤ 1/32
  price : 0 ≤ P
  slots : m ≤ N
  padded : 2 ≤ N

namespace Config

variable {ι : Type} {I : Instance ι} {m k : ℕ} (C : Config I m k)

abbrev d := Scale.depth C.η C.N
abbrev n := Scale.tokens C.η C.N
abbrev State := Option (RecordState.State C.n m k)
abbrev Pick (ι : Type) (k : ℕ) := ι × Fin k
abbrev History (ι : Type) (k : ℕ) := List (Pick ι k)
abbrev A := Action C.State (Fin k × ι) (History ι k)

def U := C.T.ids.length * C.P

def terminal : C.State → ℚ
  | none => -C.U
  | some _ => 0

def initial : C.State :=
  some ⟨fun _ => RecordState.empty,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩⟩

def states : List C.State :=
  none :: (RecordState.states C.n m k).map some

theorem covered (s : C.State) : s ∈ C.states := by
  cases s with
  | none => exact List.mem_cons_self
  | some a => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,RecordState.covered _,rfl⟩)

theorem padded_slots : m ≤ 2^C.d :=
  (C.slots.trans (Scale.padded_ge C.accuracy (by linarith [C.upper]) _)).trans (Scale.leaves _ _)

def allowed (i : ι) (c : Fin k) : Bool :=
  C.permit i c && decide (I.profit i ≤ C.P ∧ I.height i ≤ delta C.η * C.width c)

def z (i : ι) (c : Fin k) := (C.n:ℚ) * I.height i / C.width c

theorem z_nonneg (i : ι) (c : Fin k) : 0 ≤ C.z i c :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (I.pos i).le) (C.positive c).le

def arrival (i : ι) (c : Fin k) (b : Bool) : Arrival (Fin k) :=
  ⟨C.T.first i,C.T.last i,c,Coin.tokens (C.z i c) b⟩

def admit (r : Fin k → RecordState) : C.State :=
  if _h : ∀ c, ((r c).tree.size : ℚ) ≤ (1-4*C.η)*C.n then
    some (RecordState.cap C.n m k r)
  else none

def next (q : Fin k → RecordState) (i : ι) (c : Fin k) (b : Bool) :=
  C.admit (Trace.advance C.d q (C.arrival i c b))

variable [Fintype ι] [DecidableEq ι]

def active (i : ι) (c : Fin k) :=
  univ.filter fun p : Fin k × ι => p.1 = c ∧ I.Active i (I.start p.2)

def accept (q : Fin k → RecordState) (i : ι) (c : Fin k) : C.A :=
  ⟨I.profit i,C.z i c,active (I := I) i c,C.next q i c,fun _ h => (i,c)::h⟩

def choices (q : Fin k → RecordState) (i : ι) : List C.A :=
  ((List.finRange k).filter (C.allowed i)).map (C.accept q i)

def stage (i : ι) : Stage C.State (Fin k × ι) (History ι k)
  | none => .one (fixed 0 none id)
  | some q => options (fixed 0 (some q) id) (C.choices q.val i)

def stages (xs : List ι) := xs.map C.stage

def tree (xs : List ι) := game C.terminal (C.stages xs)

def lives : History ι k → (Fin k × ι → ℚ)
  | [] => fun _ => 0
  | (i,c)::h => fun j => if j ∈ active (I := I) i c then lives h j + C.z i c else lives h j

def legal (h : History ι k) : Prop :=
  (h.map Prod.fst).Nodup ∧ (∀ p ∈ h, C.allowed p.1 p.2 = true)

def ok (h : History ι k) : Prop :=
  C.legal h ∧ ∀ j, C.lives h j ≤ (1-2*C.η)*C.n

instance ok_decidable : DecidablePred C.ok := by
  intro h
  unfold ok legal
  infer_instance

omit [Fintype ι] [DecidableEq ι] in
theorem trim_record {xs : List (Arrival (Fin k))} {a : Arrival (Fin k)}
    (ht : atMost a.start xs) (ho : Ordered m xs) (hl : a.start ≤ a.last)
    (he : a.last < m) (c : Fin k) :
    (record C.d (a::xs) c).expire C.d a.start = record C.d (a::xs) c := by
  have hold := ho.valid C.padded_slots ht c
  rw [record,Trace.advance]
  split
  · have hh := hold.accept hl he C.padded_slots a.copies
    exact congrArg (fun q => RecordState.mk q _) hh.count.clean
  · exact congrArg (fun q => RecordState.mk q _) hold.count.clean

omit [Fintype ι] [DecidableEq ι] in
theorem admit_spec {xs : List (Arrival (Fin k))} {a : Arrival (Fin k)}
    (ht : atMost a.start xs) (ho : Ordered m xs) (hl : a.start ≤ a.last) (he : a.last < m) :
    let q := record C.d (a::xs)
    (C.admit q = none ↔ ¬pass C.d C.η C.n a.start q) ∧
    ∀ r, C.admit q = some r → r.val = q ∧ pass C.d C.η C.n a.start q := by
  let q := record C.d (a::xs)
  have heq (c : Fin k) : (q c).expire C.d a.start = q c := C.trim_record ht ho hl he c
  have hh : pass C.d C.η C.n a.start q ↔
      ∀ c, ((q c).tree.size : ℚ) ≤ (1-4*C.η)*C.n := by simp only [pass,heq]
  change (C.admit q = none ↔ ¬pass C.d C.η C.n a.start q) ∧
    ∀ r, C.admit q = some r → r.val = q ∧ pass C.d C.η C.n a.start q
  by_cases hp : pass C.d C.η C.n a.start q
  · have hb (c : Fin k) : (q c).tree.size ≤ C.n ∧ (q c).stop ≤ m := by
      have ht' := (Ordered.cons ho ht hl he).valid C.padded_slots (head_time ht) c
      have hm : (1-4*C.η)*(C.n:ℚ) ≤ C.n :=
        mul_le_of_le_one_left (by positivity) (by linarith [C.accuracy])
      exact ⟨by exact_mod_cast ((hh.mp hp) c).trans hm,ht'.endpoint⟩
    simp [admit,hh.mp hp,RecordState.cap,hb,hp]
  · simp [admit,mt hh.mpr hp,hp]

end Config
end SAP.Cells.Fixed
