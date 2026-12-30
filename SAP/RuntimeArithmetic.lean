/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.Runtime

@[expose] public section

/-! # Exact binary rational operations, counters and comparisons -/
namespace SAP.Runtime.Runs
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}

section
variable {f g : Ω → Bool}

theorem and (h : Runs e f) (k : Runs e g) : Runs e (fun x => f x && g x) :=
  (h.pair k).call bool_and

theorem or (h : Runs e f) (k : Runs e g) : Runs e (fun x => f x || g x) :=
  (h.pair k).call bool_or

theorem negBool (h : Runs e f) : Runs e (fun x => !f x) := h.call bool_not

variable {p q : Ω → Prop} [DecidablePred p] [DecidablePred q]

theorem conj (h : Runs e (fun x => decide (p x))) (k : Runs e (fun x => decide (q x))) :
    Runs e (fun x => decide (p x ∧ q x)) :=
  (h.and k).congr fun x => by simp

theorem disj (h : Runs e (fun x => decide (p x))) (k : Runs e (fun x => decide (q x))) :
    Runs e (fun x => decide (p x ∨ q x)) :=
  (h.or k).congr fun x => by simp

theorem compl (h : Runs e (fun x => decide (p x))) :
    Runs e (fun x => decide (¬p x)) :=
  h.negBool.congr fun x => by simp

theorem imp (h : Runs e (fun x => decide (p x))) (k : Runs e (fun x => decide (q x))) :
    Runs e (fun x => decide (p x → q x)) :=
  (h.compl.disj k).congr fun x => by simp [imp_iff_not_or]

theorem test (h : Runs e f) : Runs e (fun x => decide (f x = true)) :=
  h.congr fun _ => by simp

end

section
variable {a b : Ω → ℕ}

theorem plus (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x + b x) :=
  (h.pair k).call unary_add

theorem subN (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x - b x) :=
  (h.pair k).call unary_sub

theorem times (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x * b x) :=
  (h.pair k).call unary_mul

theorem divN (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x / b x) :=
  (h.pair k).call unary_div

theorem modN (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x % b x) :=
  (h.pair k).call unary_mod

theorem powN (h : Runs e a) (d : ℕ) : Runs e (fun x => a x ^ d) :=
  h.call (unary_pow d)

theorem leN (h : Runs e a) (k : Runs e b) : Runs e (fun x => decide (a x ≤ b x)) :=
  (h.pair k).call unary_le

theorem ltN (h : Runs e a) (k : Runs e b) : Runs e (fun x => decide (a x < b x)) :=
  (h.pair k).call unary_lt

theorem cast (h : Runs e a) : Runs e (fun x => (a x : ℚ)) :=
  h.call (rat_natCast.comp unary_to_binary)

theorem range (h : Runs e a) : Runs e (fun x => List.range (a x)) :=
  h.call ComputableInPolyTime.range

end

section
variable {a b : Ω → ℚ}

theorem add (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x + b x) :=
  (h.pair k).call rat_add

theorem sub (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x - b x) :=
  (h.pair k).call rat_sub

theorem mul (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x * b x) :=
  (h.pair k).call rat_mul

theorem div (h : Runs e a) (k : Runs e b) : Runs e (fun x => a x / b x) :=
  (h.pair k).call rat_div

theorem pow (h : Runs e a) {n : Ω → ℕ} (k : Runs e n) : Runs e (fun x => a x ^ n x) :=
  (h.pair k).call rat_pow

theorem neg (h : Runs e a) : Runs e (fun x => -a x) := h.call rat_neg

theorem inv (h : Runs e a) : Runs e (fun x => (a x)⁻¹) := h.call rat_inv

theorem le (h : Runs e a) (k : Runs e b) : Runs e (fun x => decide (a x ≤ b x)) :=
  (h.pair k).call rat_le

theorem lt (h : Runs e a) (k : Runs e b) : Runs e (fun x => decide (a x < b x)) :=
  (h.pair k).call rat_lt

theorem min (h : Runs e a) (k : Runs e b) : Runs e (fun x => Min.min (a x) (b x)) :=
  (h.pair k).call rat_min

theorem max (h : Runs e a) (k : Runs e b) : Runs e (fun x => Max.max (a x) (b x)) :=
  (h.pair k).call rat_max

theorem sum {v : Ω → List ℚ} (h : Runs e v) : Runs e (fun x => (v x).sum) :=
  h.call rat_sum

theorem prod {v : Ω → List ℚ} (h : Runs e v) : Runs e (fun x => (v x).prod) :=
  h.call rat_prod

theorem foldMax {v : Ω → List ℚ} (h : Runs e v) (k : Runs e a) :
    Runs e (fun x => (v x).foldl Max.max (a x)) :=
  (k.pair h).call rat_listMaxD

theorem foldMin {v : Ω → List ℚ} (h : Runs e v) (k : Runs e a) :
    Runs e (fun x => (v x).foldl Min.min (a x)) :=
  (k.pair h).call rat_listMinD

end

end SAP.Runtime.Runs
