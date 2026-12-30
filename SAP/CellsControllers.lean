/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsMixedStable

@[expose] public section

/-!
# An explicit sweep of the two outer bands

Each active edge stores a controller, including a guessed witness
slot. The scalar used to rank a slot is the larger of the two
controller minima. The only required equality check is local, at the
guessed slot. An absent controller supplies the full outer band.
-/
namespace SAP.Mixed
open Finset Cells
open Quantitative.Path.Sweep (Here)
open Quantitative.Cutoff (e)

structure Controls (ι K : Type) where
  cards : List K
  covered : ∀ j, j ∈ cards
  label : K → ι
  limit : K → ℚ
  witness : K → ℕ
  space : Bool → K → ℚ
  address : Bool → K → ℚ
  slots : Finset ℚ
  radius : ℚ
  positive : 0 ≤ radius
  listed : radius ∈ slots
  allowed : ∀ j, limit j ∈ slots
  top : ∀ j, limit j ≤ radius
  bound : ∀ d j, space d j ≤ limit j

namespace Controls
abbrev Frame (K : Type) := Bool → Option K
abbrev State (K : Type) (m : ℕ) := Fin (m+1) × Frame K
abbrev Arc (K : Type) (m : ℕ) := Fin m × Frame K

variable {ι K : Type} {X : Instance ι} {m : ℕ} (T : Schedule X m) (C : Controls ι K)

def blank : Frame K := fun _ => none

def frames : List (Frame K) :=
  let names := none :: C.cards.map some
  (names ×ˢ names).map fun p d => if d then p.2 else p.1

theorem mem_frames (f : Frame K) : f ∈ C.frames := by
  have hh (d : Bool) : f d ∈ none::C.cards.map some := by
    cases f d with
    | none => exact List.mem_cons_self
    | some j => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,C.covered _,rfl⟩)
  exact List.mem_map.mpr ⟨(f false,f true),List.mem_product.mpr ⟨hh _,hh _⟩,
    by funext d; cases d <;> rfl⟩

def levels (f : Frame K) (d : Bool) := (f d).elim C.radius C.limit
def free (f : Frame K) (d : Bool) := (f d).elim C.radius (C.space d)
def scalar (f : Frame K) := max (C.levels f false) (C.levels f true)

def profile (X : Instance ι) (m : ℕ) : Profile ι (Arc K m) where
  slots := C.slots
  scalar x := C.scalar x.2
  floor x := C.levels x.2
  space x := C.free x.2
  allow i := decide (X.height i ≤ C.radius)

theorem scalar_mem (f : Frame K) : C.scalar f ∈ C.slots := by
  have hh (d) : C.levels f d ∈ C.slots := by
    unfold levels
    cases f d
    · exact C.listed
    · exact C.allowed _
  unfold scalar
  rcases max_choice (C.levels f false) (C.levels f true) with h|h <;> rw [h] <;> exact hh _

theorem bounded (X : Instance ι) (m : ℕ) : (C.profile X m).Bounded := by
  intro x d
  change C.free x.2 d ≤ C.levels x.2 d
  unfold levels free
  cases x.2 d
  · exact le_rfl
  · exact C.bound _ _

def left (x : Arc K m) : State K m :=
  (x.1.castSucc,fun d => (x.2 d).filter fun j => decide (T.first (C.label j) < x.1.val))

def right (x : Arc K m) : State K m :=
  (x.1.succ,fun d => (x.2 d).filter fun j => decide (x.1.val < T.last (C.label j)))

def initial (K : Type) (m : ℕ) : State K m := (0,blank)
def terminal (K : Type) (m : ℕ) : State K m := (Fin.last m,blank)

variable [DecidableEq ι] [DecidableEq K]
def Good (x : Arc K m) := ∀ d, ∀ j ∈ x.2 d,
  Here T (C.label j) x.1.val ∧ Here T (C.label j) (C.witness j) ∧
  (C.witness j = x.1.val → C.limit j = C.scalar x.2) ∧
  C.radius < X.height (C.label j) ∧ 0 ≤ C.limit j ∧
  e*C.limit j/2 ≤ C.space d j ∧
  C.free x.2 false ≤ C.address d j ∧
  C.address d j + X.height (C.label j) ≤ X.capacity - C.free x.2 true ∧
  ∀ b, ∀ l ∈ x.2 b, if C.label j = C.label l then C.address d j = C.address b l
    else C.address d j + X.height (C.label j) ≤ C.address b l ∨
      C.address b l + X.height (C.label l) ≤ C.address d j


instance decGood (x : Arc K m) : Decidable (C.Good T x) := by unfold Good; infer_instance

def present (f : Frame K) (i : ι) := ∃ d : Bool, ∃ j ∈ f d, C.label j = i

instance (f : Frame K) (i : ι) : Decidable (C.present f i) := by unfold present; infer_instance

def edges (t : Fin m) (s : State K m) :=
  (C.frames.map fun f => (t,f)).filter fun x => decide (C.left T x = s ∧ C.Good T x)

theorem mem_edges {x : Arc K m} {t : Fin m} {s : State K m} :
    x ∈ C.edges T t s ↔ x.1 = t ∧ C.left T x = s ∧ C.Good T x := by
  rw [edges,List.mem_filter,decide_eq_true_eq]
  exact and_congr_left fun _ =>
    ⟨fun h => by obtain ⟨f,_,rfl⟩ := List.mem_map.mp h; rfl,
      fun h => List.mem_map.mpr ⟨x.2,C.mem_frames _,by rw [← h]⟩⟩

variable [Fintype ι]

def charge (x : Arc K m) := univ.filter fun i => C.present x.2 i ∧ T.first i = x.1.val

def sweep : Levels.Sweep ι (State K m) (Arc K m) m where
  start := initial _ _
  accepts s := decide (s = terminal _ _)
  vertices := List.finRange (m+1) ×ˢ C.frames
  covered s := List.mem_product.mpr ⟨List.mem_finRange s.1,C.mem_frames s.2⟩
  edges := C.edges T
  time := Prod.fst
  timestamp _ _ _ h := ((C.mem_edges T).mp h).1
  dst := C.right T
  allow := fun _ _ => false
  offer := fun _ _ => false
  witness := fun _ _ => false
  reward x := X.value (C.charge T x)

theorem sizes :
    (C.sweep T).vertices.length = (m+1)*(C.cards.length+1)^2 ∧
    ∀ t s, ((C.sweep T).edges t s).length ≤ (C.cards.length+1)^2 := by
  have he : C.frames.length = (C.cards.length+1)^2 := by
    simp only [frames,List.length_product,List.length_cons,List.length_map,pow_two]
  exact ⟨by simp [sweep,List.length_product,he],
    by
      intro t s
      change (C.edges T t s).length ≤ _
      rw [edges]
      refine (List.length_filter_le _ _).trans_eq ?_
      rw [List.length_map,he]⟩

end Controls
end SAP.Mixed
