/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsPolicy

@[expose] public section

/-!
# Backward induction on compressed states

Only a compressed state determines the permissible next moves, the
reward increment, and the token transition. The full witness and
running payoff are carried along the one selected play. An action
with zero mean token count implements a deterministic transition.
-/

namespace SAP.Cells.Planner
open Coin Game

variable {σ β α : Type}

structure Action (σ β α : Type) where
  reward : ℚ
  z : ℚ
  active : Finset β
  next : Bool → σ
  remember : Bool → α → α

inductive Menu (σ β α : Type) where
  | one (a : Action σ β α)
  | fork (left right : Menu σ β α)

abbrev Stage (σ β α : Type) := σ → Menu σ β α

abbrev Row (σ : Type) := List (σ × ℚ)

structure Step (σ β α : Type) where
  state : σ
  update : α → α
  reward : ℚ
  weight : β → ℚ

variable [DecidableEq σ]

def read (r : Row σ) (s : σ) : ℚ := (r.lookup s).getD 0

def tabulate (states : List σ) (v : σ → ℚ) : Row σ :=
  states.map fun s => (s,v s)

theorem read_table {states : List σ} {s : σ} (hs : s ∈ states) (v : σ → ℚ) :
    read (tabulate states v) s = v s := by
  induction states with
  | nil => simp at hs
  | cons a xs ih =>
    by_cases h : s = a
    · simp [read,tabulate,h]
    · have he := ih ((List.mem_cons.mp hs).resolve_left h)
      simpa [read,tabulate,List.lookup_cons,beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr (Ne.symm h)] using he

def price (r : Row σ) : Menu σ β α → ℚ
  | .one a => a.reward + mean a.z (fun b => read r (a.next b))
  | .fork l h => max (price r l) (price r h)

abbrev Future (σ β α : Type) := σ → α → ℚ → Game β α

def unfoldMenu (F : Future σ β α) (x : α) (v : ℚ) : Menu σ β α → Game β α
  | .one a => .toss a.z a.active
    (F (a.next true) (a.remember true x) (v+a.reward))
    (F (a.next false) (a.remember false x) (v+a.reward))
  | .fork l h => .choose (unfoldMenu F x v l) (unfoldMenu F x v h)

def Represents (r : Row σ) (F : Future σ β α) : Prop :=
  ∀ s x v, (F s x v).value = v + read r s

variable {r : Row σ} {F : Future σ β α}

theorem menu_price (hr : Represents r F) (x : α) (v : ℚ) (m : Menu σ β α) :
    (unfoldMenu F x v m).value = v + price r m := by
  induction m with
  | one a =>
    simp only [unfoldMenu,value,hr _ _ _,price,mean]
    have h := prob_total a.z
    linarith [congrArg (fun z => z*(v+a.reward)) h]
  | fork l h il ih => rw [unfoldMenu,value,il,ih,price,add_max]

variable [Fintype β] [DecidableEq β] (η cost : ℚ)

def trial (r : Row σ) (M : β → ℚ) (a : Action σ β α) (b : Bool) :=
  read r (a.next b) - cost * ∑ k, advance η M a.z a.active b k

def bit (r : Row σ) (M : β → ℚ) (a : Action σ β α) :=
  decide (0 < prob a.z true ∧ trial η cost r M a false ≤ trial η cost r M a true)

def execute (r : Row σ) (M : β → ℚ) : Menu σ β α → Step σ β α
  | .one a =>
    let b := bit η cost r M a
    ⟨a.next b,a.remember b,a.reward,advance η M a.z a.active b⟩
  | .fork l h =>
    if price r h ≤ price r l then execute r M l else execute r M h

theorem bit_eq (hr : Represents r F) (x : α) (v : ℚ) (M : β → ℚ) (a : Action σ β α) :
    takeUp η cost M a.z a.active
      (F (a.next true) (a.remember true x) (v+a.reward))
      (F (a.next false) (a.remember false x) (v+a.reward)) = bit η cost r M a := by
  apply Bool.eq_iff_iff.mpr
  rw [takeUp,bit,decide_eq_true_eq,decide_eq_true_eq]
  simp only [adjusted,hr _ _ _,trial,add_sub_assoc,add_le_add_iff_left]

theorem execute_eq (hr : Represents r F) (x : α) (v : ℚ) (M : β → ℚ) (m : Menu σ β α) :
    run η cost (unfoldMenu F x v m) M =
      let a := execute η cost r M m
      run η cost (F a.state (a.update x) (v+a.reward)) a.weight := by
  induction m with
  | one a =>
    simp only [unfoldMenu,run,bit_eq η cost hr,execute]
    cases bit η cost r M a <;> rfl
  | fork l h il ih =>
    simp only [unfoldMenu,run,menu_price hr,add_le_add_iff_left,execute]
    split <;> assumption

variable (terminal : σ → ℚ) (states : List σ)

/-- The exponentially branching tree is only the specification. -/
def game : List (Stage σ β α) → Future σ β α
  | [], s, x, v => .leaf x (v+terminal s)
  | m::rest, s, x, v => unfoldMenu (game rest) x v (m s)

/-- One row per time step and one final row for terminal rewards. -/
def build : List (Stage σ β α) → List (Row σ)
  | [] => [tabulate states terminal]
  | m::rest =>
    let rows := build rest
    tabulate states (fun s => price (rows.headD []) (m s)) :: rows

omit [Fintype β] [DecidableEq β] in
theorem rows_length (ms : List (Stage σ β α)) :
    (build terminal states ms).length = ms.length + 1 := by
  induction ms <;> simp [build, *]

omit [Fintype β] [DecidableEq β] in
theorem row_width (ms : List (Stage σ β α)) (r : Row σ) (h : r ∈ build terminal states ms) :
    r.length = states.length := by
  induction ms with
  | nil =>
    simp only [build,List.mem_singleton] at h
    simp [h,tabulate]
  | cons m rest ih =>
    rw [build] at h
    rcases List.mem_cons.mp h with rfl|h'
    · simp [tabulate]
    · exact ih h'

omit [Fintype β] [DecidableEq β] in
theorem exact_rows (hs : ∀ s, s ∈ states) (ms : List (Stage σ β α)) :
    Represents ((build terminal states ms).headD []) (game terminal ms) := by
  induction ms with
  | nil =>
    intro s x v
    simpa only [build,List.headD_cons,game,value] using
      congrArg (v+·) (read_table (hs s) terminal).symm
  | cons m rest ih =>
    intro s x v
    simp only [build,List.headD_cons,game,menu_price ih,read_table (hs s)]

/-- Traverse the menus using the rows already computed. -/
def forward : List (Stage σ β α) → List (Row σ) → σ → α → ℚ → (β → ℚ) → α × ℚ
  | [], _, s, x, v, _ => (x,v+terminal s)
  | m::rest, rows, s, x, v, M =>
    let action := execute η cost (rows.headD []) M (m s)
    forward rest rows.tail action.state (action.update x) (v+action.reward) action.weight

def plan (ms : List (Stage σ β α)) (s : σ) (x : α) (v : ℚ) (M : β → ℚ) :=
  forward η cost terminal ms (build terminal states ms).tail s x v M

theorem plan_eq (hs : ∀ s, s ∈ states) (ms : List (Stage σ β α))
    (s : σ) (x : α) (v : ℚ) (M : β → ℚ) :
    plan η cost terminal states ms s x v M = run η cost (game terminal ms s x v) M := by
  unfold plan
  induction ms generalizing s x v M with
  | nil => rfl
  | cons m rest ih =>
    rw [game,execute_eq η cost (exact_rows terminal states hs rest),build]
    simp only [List.tail_cons,forward]
    exact ih _ _ _ _

end SAP.Cells.Planner
