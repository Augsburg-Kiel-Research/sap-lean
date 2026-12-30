/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeZoneChart

@[expose] public section

/-!
# Reading a time path in either direction

An ordinary path uses two frontier states. On each side of the
common cut it is encoded by a tape whose committed first edge
fixes the first frontier. The last frontier is a parameter.
-/
namespace SAP.Quantitative.Trim
variable {E S : Type}

structure Map (E S : Type) where
  src : E → S
  dst : E → S

namespace Map
variable (M : Map E S)

inductive Journey : S → S → List E → Prop
  | stay (a : S) : Journey a a []
  | next {e : E} {a b : S} {es : List E} :
      M.src e = a → Journey (M.dst e) b es → Journey a b (e::es)

def back : Map E S := ⟨M.dst,M.src⟩

def start (b : S) (e : Option E) := e.elim b M.src

def tape [DecidableEq S] (edges : List E) (limit prize : E → ℚ) (k : ℕ) (b : S) (e : Option E) :
    Tape E :=
  ⟨edges,fun i j => decide (M.dst i = M.start b j),e,limit,prize,k⟩

variable {M} {a b c : S} {xs ys : List E}

theorem Journey.append (h : M.Journey a b xs) (g : M.Journey b c ys) :
    M.Journey a c (xs ++ ys) := by
  induction h with
  | stay => exact g
  | next he _ ih => exact .next he (ih g)

theorem one (M : Map E S) (e : E) : M.Journey (M.src e) (M.dst e) [e] :=
  .next rfl (.stay _)

theorem Journey.reverse (h : M.Journey a b xs) : M.back.Journey b a xs.reverse := by
  induction h with
  | stay => exact .stay _
  | @next e a b es he _ ih =>
    subst a
    rw [List.reverse_cons]
    exact ih.append (M.back.one e)

variable [DecidableEq S] {edges : List E} {limit prize : E → ℚ} {k : ℕ} {e f j : Option E}

omit [DecidableEq S] in
theorem Journey.commit (h : M.Journey a b xs) :
    M.start b xs.head? = a := by
  cases h with
  | stay => rfl
  | next he => exact he

omit [DecidableEq S] in
theorem head_mem (h : ∀ i ∈ xs, i ∈ edges) : xs.head? ∈ none :: edges.map some := by
  cases xs with
  | nil => exact List.mem_cons_self
  | cons i xs => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h _ List.mem_cons_self,rfl⟩)

theorem Journey.encode (h : M.Journey a b xs) (hg : ∀ i ∈ xs, i ∈ edges) :
    (M.tape edges limit prize k b e).Walk xs.head? none xs := by
  induction h with
  | stay => exact .endAt _
  | next he hh ih =>
    exact .take (hg _ List.mem_cons_self) (decide_eq_true hh.commit.symm)
      (ih fun _ hi => hg _ (List.mem_cons_of_mem _ hi))

theorem decode (h : (M.tape edges limit prize k b e).Walk f j xs) :
    M.Journey (M.start b f) (M.start b j) xs := by
  induction h with
  | endAt => exact .stay _
  | @take i a c es _ hn _ ih =>
    have he : M.dst i = M.start b a := of_decide_eq_true hn
    rw [← he] at ih
    exact .next rfl ih

end Map
end SAP.Quantitative.Trim
