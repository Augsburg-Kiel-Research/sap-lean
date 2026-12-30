/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsReverseOutput
public import SAP.CellsBundles

@[expose] public section

/-!
# Lifetime witness tests

One suffix register per test stores the earliest witnessing slot, with
the time horizon as the failure value. In a mixed gap two registers
suffice, independently of the number of tasks, slots and cells.
-/
namespace SAP.Cells.Witness
open Bundles

variable {ι σ E : Type} {I : Instance ι} {m k q : ℕ}
    (T : Schedule I m) (D : Diagram ι σ E k) (w : E → Fin q → Bool)

def start (i : ι) : Fin (m+1) :=
  ⟨T.first i,(T.length i).trans_lt ((T.ends i).trans (Nat.lt_succ_self _))⟩

def update (i : ι) (e : E) (t : Expiry m q) : Expiry m q :=
  fun j => if w e j then min (start T i) (t j) else t j

def query (k : ℕ) : Reverse ι E (Expiry m q) k where
  states := clocks m q
  covered := mem_clocks
  last := fun _ => ⟨m,Nat.lt_succ_self _⟩
  back := update T w
  test i e t _ := decide (∀ j, (update T w i e t j).val ≤ T.last i)

def sees (i : ι) (j : Fin q) (xs : List ι) (es : List E) :=
  ∃ p ∈ xs.zip es, w p.2 j ∧ T.first p.1 ≤ T.last i

theorem summary (k : ℕ) (i : ι) (j : Fin q) (xs : List ι) (es : List E) :
    ((query T w k).summary xs es j).val ≤ T.last i ↔ sees T w i j xs es := by
  induction xs generalizing es with
  | nil => cases es <;> simp [query,Reverse.summary,sees,(T.ends i).not_ge]
  | cons a xs ih =>
    cases es with
    | nil => simp [query,Reverse.summary,sees,(T.ends i).not_ge]
    | cons e es =>
      rw [Reverse.summary]
      change (update T w a e ((query T w k).summary xs es) j).val ≤ _ ↔ _
      have h := ih es
      by_cases hw : w e j
      · simp [update,hw,start,Fin.val_min,min_le_iff,sees] at h ⊢
        exact or_congr_right h
      · simpa [update,hw,sees] using h

variable [DecidableEq ι] [DecidableEq σ]

def suffix (i : ι) (xs : List ι) (es : List E) :=
  (xs.zip es).dropWhile (fun p => p.1 != i)

theorem permission {i : ι} {c : Fin k} {xs : List ι} {es : List E} {s : σ}
    (hr : D.Route xs s es) (hi : i ∈ xs) :
    (query T w k).permits T D i c xs es = true ↔ D.permitted T i c xs es ∧
      ∀ j, ∃ p ∈ suffix i xs es, w p.2 j ∧ T.first p.1 ≤ T.last i := by
  induction xs generalizing es s with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨e,he,t,rfl,ht⟩ := D.advance hr
    by_cases h : i = a
    · subst a
      rw [Reverse.head T D _ ht,Diagram.permitted_head]
      have hq : (query T w k).test i e ((query T w k).summary xs t) c = true ↔
          ∀ j, sees T w i j (i::xs) (e::t) := by
        change decide (∀ j, (update T w i e ((query T w k).summary xs t) j).val ≤ T.last i) = true ↔ _
        rw [decide_eq_true_eq]
        exact forall_congr' (fun j => summary T w k i j (i::xs) (e::t))
      rw [hq]
      have he : suffix i (i::xs) (e::t) = (i::xs).zip (e::t) := by
        simp [suffix]
      rw [he]
      unfold sees
      tauto
    · rw [Reverse.tail T D _ h,Diagram.permitted_tail T D h,ih ht ((List.mem_cons.mp hi).resolve_left h)]
      simp [suffix,Ne.symm h]

omit [DecidableEq ι] [DecidableEq σ] in
theorem sizes :
    ((query T w k).diagram D).vertices.length = D.vertices.length*((m+1)^q+1) ∧
    ∀ i s, (((query T w k).diagram D).edges i s).length ≤ (D.edges i s.1).length * (m+1)^q := by
  simpa only [query,length_clocks] using (query T w k).sizes D

end SAP.Cells.Witness
