/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGraphOutput

@[expose] public section

/-!
# A layered network with additive rewards

Each transition processes one input label, in order of arrival. Its
limit gives the first slot on which an earlier choice of that cell
would be invalid, with the full time horizon as the unrestricted value.
The allowed field specifies the permissions at the arrival itself.
A backward pass stores a longest continuation for each state at each
layer. Paths and their edge lists are written in chronological order.
-/
namespace SAP.Cells

structure Network (ι σ E : Type) (k : ℕ) where
  start : σ
  vertices : List σ
  covered : ∀ s, s ∈ vertices
  edges : ι → σ → List E
  total : ∀ i s, edges i s ≠ []
  dst : E → σ
  limit : E → Fin k → ℕ
  allowed : E → Fin k → Bool
  reward : E → ℚ

namespace Network
variable {ι σ E : Type} {k : ℕ} (N : Network ι σ E k)

def rewardOf (es : List E) := (es.map N.reward).sum

def Route : List ι → σ → List E → Prop
  | [],_,[] => True
  | i::xs,s,e::es => e ∈ N.edges i s ∧ Route xs (N.dst e) es
  | _,_,_ => False

instance routeDec [DecidableEq E] (xs : List ι) (s : σ) (es : List E) :
    Decidable (N.Route xs s es) :=
  match xs,es with
  | [],[] => isTrue trivial
  | [],_::_ => isFalse id
  | _::_,[] => isFalse id
  | _::xs,_::es =>
    have : ∀ u, Decidable (N.Route xs u es) := fun u => routeDec xs u es
    by rw [Route]; infer_instance

abbrev Row (σ E : Type) := List (σ × List E)

variable [DecidableEq σ]

def read (r : Row σ E) (s : σ) := (r.lookup s).getD []

def step (i : ι) (r : Row σ E) (s : σ) :=
  (((N.edges i s).map fun e => e :: read r (N.dst e)).argmax N.rewardOf).getD []

def table : List ι → Row σ E
  | [] => []
  | i::xs =>
    let r := table xs
    N.vertices.map fun s => (s,N.step i r s)

def best (xs : List ι) (s : σ) := read (N.table xs) s

def value (xs : List ι) (s : σ) := N.rewardOf (N.best xs s)

theorem read_row {s : σ} {vs : List σ} (hs : s ∈ vs) (f : σ → List E) :
    read (vs.map fun v => (v,f v)) s = f s := by
  induction vs with
  | nil => simp at hs
  | cons a xs ih =>
    by_cases h : s = a
    · simp [read,h]
    · have he := ih ((List.mem_cons.mp hs).resolve_left h)
      simpa [read,List.lookup_cons,beq_eq_false_iff_ne.mpr h,
        beq_eq_false_iff_ne.mpr (Ne.symm h)] using he

theorem best_mem (i : ι) (xs : List ι) (s : σ) :
    N.best (i::xs) s ∈
      ((N.edges i s).map fun e => e::N.best xs (N.dst e)).argmax N.rewardOf := by
  rw [best,table,read_row (N.covered s)]
  unfold step best
  cases h : ((N.edges i s).map fun e => e::read (N.table xs) (N.dst e)).argmax N.rewardOf with
  | none => exact (N.total i s (List.map_eq_nil_iff.mp (List.argmax_eq_none.mp h))).elim
  | some a => rfl

theorem best_route (xs : List ι) (s : σ) : N.Route xs s (N.best xs s) := by
  induction xs generalizing s with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨e,he,h⟩ := List.mem_map.mp (List.argmax_mem (N.best_mem i xs s))
    rw [← h,Route]
    exact ⟨he,ih _⟩

theorem bellman {i : ι} {s : σ} {e : E} (xs : List ι) (he : e ∈ N.edges i s) :
    N.reward e + N.value xs (N.dst e) ≤ N.value (i::xs) s :=
  List.le_of_mem_argmax (List.mem_map.mpr ⟨e,he,rfl⟩) (N.best_mem i xs s)

theorem table_size (xs : List ι) : (N.table xs).length ≤ N.vertices.length := by
  cases xs <;> simp [table]

omit [DecidableEq σ] in
theorem Route.length {N : Network ι σ E k} {xs : List ι} {s : σ} {es : List E}
    (h : N.Route xs s es) : es.length = xs.length := by
  induction xs generalizing s es with
  | nil => cases es <;> simp_all [Route]
  | cons i xs ih =>
    cases es with
    | nil => contradiction
    | cons e es => exact congrArg Nat.succ (ih h.2)

variable {I : Instance ι} {m : ℕ} (T : Schedule I m) [DecidableEq ι]

def tail (T : Schedule I m) (i : ι) := (T.ids.reverse.dropWhile fun j => j != i).tail

theorem tail_eq {ys xs : List ι} {i : ι} (hs : ys ++ i::xs = T.ids.reverse) :
    tail T i = xs := by
  have hn := List.nodup_reverse.mpr T.nodup
  rw [← hs] at hn
  have hi : i ∉ ys := fun h =>
    (List.nodup_append.mp hn).2.2 i h i List.mem_cons_self rfl
  unfold tail
  rw [← hs]
  clear hs hn
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have h : a ≠ i := fun e => hi (List.mem_cons.mpr (.inl e.symm))
    simpa [h] using ih (fun h => hi (List.mem_cons_of_mem _ h))

def fee (i : ι) (s : σ) (e : E) :=
  max 0 (N.value (i::tail T i) s - N.reward e - N.value (tail T i) (N.dst e))

def graph : Graph ι σ (E × ℚ) k where
  start := N.start
  vertices := N.vertices
  covered := N.covered
  edges i s := (N.edges i s).map fun e => (e,N.fee T i s e)
  dst a := N.dst a.1
  limit a := N.limit a.1
  allowed a := N.allowed a.1
  loss a := max 0 a.2
  nonneg _ := le_max_left _ _

theorem edge {ys xs : List ι} {i : ι} (hs : ys ++ i::xs = T.ids.reverse)
    {s : σ} {a : E × ℚ} (ha : a ∈ (N.graph T).edges i s) :
    a.1 ∈ N.edges i s ∧
    (N.graph T).loss a = N.value (i::xs) s - N.reward a.1 - N.value xs (N.dst a.1) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have h := N.bellman xs he
  have h' : 0 ≤ N.value (i::xs) s - N.reward e - N.value xs (N.dst e) := by linarith
  exact ⟨he,by simp only [graph,fee,tail_eq T hs,max_eq_right h']⟩

end Network
end SAP.Cells
