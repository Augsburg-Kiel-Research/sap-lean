/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGuarantee

@[expose] public section

/-!
# Compiling the list of legal actions at a vertex

The compulsory action can be rejection, a fallback continuation, or
one outgoing arc. Each optional action is a legal alternative. A
deterministic action neither consumes a coin from the comparison nor
changes any of the true loads.
-/

namespace SAP.Cells.Planner
open Game Coin

variable {ι σ β α : Type}

def options (a : Action σ β α) : List (Action σ β α) → Menu σ β α
  | [] => .one a
  | b::bs => .fork (.one b) (options a bs)

def fixed (p : ℚ) (s : σ) (f : α → α) : Action σ β α :=
  ⟨p,0,∅,fun _ => s,fun _ => f⟩

variable [DecidableEq ι] {zs : ι → ℚ} {S : Finset ι}
    {score : (ι → Bool) → ℚ} {F : Future σ β α} {x : α} {v : ℚ}
    {a b : Action σ β α} {bs : List (Action σ β α)}

theorem replay_option (hb : b ∈ a::bs)
    (h : Replay zs S (unfoldMenu F x v (.one b)) score) :
    Replay zs S (unfoldMenu F x v (options a bs)) score := by
  induction bs with
  | nil =>
    obtain rfl := List.mem_singleton.mp hb
    exact h
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact .right (ih List.mem_cons_self)
    · rcases List.mem_cons.mp hb with rfl|hb
      · exact .left h
      · exact .right (ih (List.mem_cons_of_mem _ hb))

theorem replay_fixed {p : ℚ} {s : σ} {f : α → α}
    (h : Replay zs S (F s (f x) (v+p)) score) :
    Replay zs S (unfoldMenu F x v (.one (fixed p s f))) score :=
  .deterministic h

theorem replay_task {i : ι} (hi : i ∈ S) (hz : b.z = zs i)
    {g : Bool → (ι → Bool) → ℚ}
    (h : ∀ bit, Replay zs (S.erase i) (F (b.next bit) (b.remember bit x) (v+b.reward)) (g bit)) :
    Replay zs S (unfoldMenu F x v (.one b)) (fun f => g (f i) f) := by
  rw [unfoldMenu,hz]
  have he : (fun f => g (f i) f) = (fun f => if f i then g true f else g false f) := by
    funext f
    cases f i <;> rfl
  rw [he]
  exact .toss hi (h true) (h false)

variable [DecidableEq β] {η L R U : ℚ} {ok : α → Prop} {T : β → ℚ} {K : β → ℕ}

theorem valid_options
    (h : ∀ b ∈ a::bs, Valid η L R U ok T K (unfoldMenu F x v (.one b))) :
    Valid η L R U ok T K (unfoldMenu F x v (options a bs)) := by
  induction bs with
  | nil => exact h a List.mem_cons_self
  | cons c cs ih =>
    refine .choose (h c (List.mem_cons_of_mem _ List.mem_cons_self)) (ih ?_)
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact h _ List.mem_cons_self
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))

theorem valid_fixed {p : ℚ} {s : σ} {f : α → α}
    (h : Valid η L R U ok T K (F s (f x) (v+p))) :
    Valid η L R U ok T K (unfoldMenu F x v (.one (fixed p s f))) := by
  rw [unfoldMenu]
  apply Valid.toss (by exact le_rfl)
  intro bit _
  simpa [fixed] using h

theorem valid_task (hz : 0 ≤ a.z)
    (h : ∀ bit, 0 < prob a.z bit → Valid η L R U ok
      (fun k => if k ∈ a.active then T k + a.z else T k)
      (fun k => if k ∈ a.active then K k + tokens a.z bit else K k)
      (F (a.next bit) (a.remember bit x) (v+a.reward))) :
    Valid η L R U ok T K (unfoldMenu F x v (.one a)) := by
  rw [unfoldMenu]
  exact .toss hz (fun b => by cases b <;> exact h _)

end SAP.Cells.Planner
