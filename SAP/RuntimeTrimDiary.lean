/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeTrimHistory

@[expose] public section

/-! # A polynomial bound for all live partial routes in the history table -/
namespace SAP.Runtime
open Quantitative Quantitative.Trim
open scoped Low
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

namespace Low
variable {Ω Γ : Type 1} {R S W B : Type} [Code R] [Code S] [Code W] [Code B]
    {e : Ω → R} {P : Ω → Book S W}
    {a b : ∀ x, (P x).σ} {l r : Ω → ℚ}
    {i : ∀ x, (P x).D.Label} {v w : ∀ x, (P x).W}
    {p q : ∀ x, (P x).Piece} {M N : ∀ x, (P x).Matrix}
    {V : Ω → Finset ℚ} {n : Ω → ℤ} {roof : Ω → ℚ}

variable {k : ℕ} {grid : Ω → List ℚ} {m : ∀ x, (P x).Moment}
    {ys : ∀ x, (P x).Diary} {c : ∀ x, (P x).σ}


open Turing.MultiTapeTM
namespace Book
variable (T : Book S W) (grid : List ℚ) (k : ℕ) (roof : ℚ) (b : T.σ)

def offsets := grid.flatMap fun v => T.D.ids.map fun i => v - T.D.X.height i

def addressSize := bits (0:ℚ) + bits (T.offsets grid)

def diarySize :=
  let keys := (T.logbook grid k roof b).keys
  keys.length * (2*(2*bits (keys.map T.moment)+1+T.pieceSize (T.addressSize grid))+1)

omit [Code S] in
theorem address_size {m : T.Moment} {p : T.Piece} {t : ℕ}
    (hp : (m,p) ∈ (T.logbook grid k roof b).table t) :
    T.Short (T.addressSize grid) p := by
  induction t generalizing m p with
  | zero => simp [History.table] at hp
  | succ t ih =>
    rcases List.mem_append.mp (List.argmax_mem (History.mem_table.mp hp).2) with g|g
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      exact fun _ => Nat.le_add_right _ _
    obtain ⟨i,v,a,c,x,y,z,hv,_,_,_,hz,rfl⟩ := History.mem_more.mp g
    have hw : v - T.D.X.height i ∈ T.offsets grid :=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨i,T.D.all i,rfl⟩⟩
    exact Short.fill (T := T) (fun _ => (bits_mem hw).trans (Nat.le_add_left _ _)) (ih hz)

theorem diary_size (t : ℕ) :
    bits (((T.logbook grid k roof b).table t).map T.entry) ≤ T.diarySize grid k roof b := by
  let G := T.logbook grid k roof b
  have ht : (G.table t).length ≤ G.keys.length := by
    cases t with
    | zero => exact Nat.zero_le _
    | succ t => exact G.table_size t
  apply bits_map ht
  rintro ⟨m,p⟩ hp
  have hm : m ∈ G.keys := by
    cases t with
    | zero => simp [History.table] at hp
    | succ t => exact (History.mem_table.mp hp).1
  have ha := T.address_size grid k roof b hp
  have hh := ha.bits_le (History.table_spec hp).pack.path
  rw [entry,bits_pair]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (bits_mem (List.mem_map_of_mem hm))) _) hh

end Book

theorem HasBook.offsets (h : HasBook e P) (hg : Runs e grid) :
    Runs e (fun x => (P x).offsets (grid x)) := by
  apply hg.selectMany
  apply Scan.map h.capture.data.ids
  exact Runs.slot.capture.sub HasJobs.item.height

theorem HasBook.diarySize (h : HasBook e P) (hg : Runs e grid) (k : ℕ)
    (roof : Ω → ℚ) (b : ∀ x, (P x).σ) :
    Bound e (fun x => (P x).diarySize (grid x) k (roof x) (b x)) := by
  have hk := h.moments hg k roof b
  have ha := (PolyBounded.const (bits (0:ℚ))).add (h.offsets hg).size
  have hb := (((PolyBounded.const 2).mul hk.size).add (.const 1)).add (h.pieceSize ha)
  exact (Scan.count hk).bound.mul (((PolyBounded.const 2).mul hb).add (.const 1))

end Low
end SAP.Runtime
