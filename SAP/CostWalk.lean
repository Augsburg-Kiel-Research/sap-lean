/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CostBook

@[expose] public section

/-! Recompute the products from the chosen actions. The forward state
is then a sublist of the input actions with one extra bit per action. -/
namespace SAP.Runtime.Policy
open Cells Cells.Planner Turing.MultiTapeTM
set_option synthInstance.maxSize 512
variable {S J H : Type}

namespace Book
variable (B : Book S J H)

abbrev Play := B.Choice × Bool
abbrev History := List B.Play

def record (p : B.Play) := (B.card p.1,p.2)
def here (s : B.σ) (h : B.History) := (h.map fun p => p.1.next p.2).headD s
def weights (h : B.History) (j : B.β) := (h.map fun p => B.mult p.1 p.2 j).prod
def saved (x : B.α) (h : B.History) := h.foldr (fun p y => p.1.remember p.2 y) x

theorem weights_cons (a : B.Choice) (d : Bool) (h : B.History) :
    B.weights ((a,d)::h) = Game.advance B.η (B.weights h) a.z a.active d := by
  funext j
  by_cases hj : j ∈ a.active <;> simp [Game.advance,hj,weights,mult,mul_comm]

variable (s : B.σ)

def play (m : B.Round) (r : Planner.Row B.σ) (h : B.History) : B.Play :=
  let a := winner r (m (B.here s h))
  (a,bit B.η B.cost r (B.weights h) a)

def walk : List B.Round → List (Planner.Row B.σ) → B.History → B.History
  | [], _, h => h
  | m::l, rs, h => walk l rs.tail (B.play s m (rs.headD []) h :: h)

def rows := (build B.terminal B.states B.stages).tail
def prefixPath (ms : List B.Round) := B.walk s ms B.rows []
def path := B.prefixPath s B.stages

theorem walk_result (l : List B.Round) (rs : List (Planner.Row B.σ)) (h : B.History)
    (x : B.α) (v : ℚ) :
    B.saved x (B.walk s l rs h) =
      (forward B.η B.cost B.terminal l rs (B.here s h) (B.saved x h) v (B.weights h)).1 := by
  induction l generalizing rs h v with
  | nil => rfl
  | cons m l ih =>
    rw [walk,forward,winning_step]
    let a := winner (rs.headD []) (m (B.here s h))
    let d := bit B.η B.cost (rs.headD []) (B.weights h) a
    have e := ih rs.tail ((a,d)::h) (v+a.reward)
    rw [weights_cons] at e
    exact e

theorem result (x : B.α) (v : ℚ) :
    (plan B.η B.cost B.terminal B.states B.stages s x v (fun _ => 1)).1 =
      B.saved x (B.path s) :=
  (B.walk_result s B.stages B.rows [] x v).symm

theorem walk_snoc (l : List B.Round) (rs : List (Planner.Row B.σ)) (h : B.History)
    (m : B.Round) :
    B.walk s (l++[m]) rs h =
      B.play s m ((rs.drop l.length).headD []) (B.walk s l rs h) :: B.walk s l rs h := by
  induction l generalizing rs h with
  | nil => simp [walk]
  | cons a l ih =>
    rw [List.cons_append,walk,ih,List.length_cons,← List.drop_tail]
    rfl

theorem path_snoc (l : List B.Round) (m : B.Round) :
    B.prefixPath s (l ++ [m]) = B.play s m ((B.rows.drop l.length).headD [])
      (B.prefixPath s l) :: B.prefixPath s l :=
  B.walk_snoc s l _ _ m

theorem path_length (l : List B.Round) :
    (B.prefixPath s l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m ih => rw [path_snoc,List.length_cons,ih]; simp

theorem path_mem {l : List B.Round} {p : B.Play} (h : p ∈ B.prefixPath s l) :
    ∃ m ∈ l, ∃ t, p.1 ∈ leaves (m t) := by
  induction l using List.reverseRecOn with
  | nil => exact False.elim (List.not_mem_nil h)
  | append_singleton l m ih =>
    rw [path_snoc] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨m,List.mem_append.mpr (.inr List.mem_cons_self),_,
        winner_mem _ (m (B.here s (B.prefixPath s l)))⟩
    obtain ⟨a,ha,hh⟩ := ih h
    exact ⟨a,List.mem_append.mpr (.inl ha),hh⟩

end Book
end SAP.Runtime.Policy
