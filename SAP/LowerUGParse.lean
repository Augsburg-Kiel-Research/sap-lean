/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGFormula

@[expose] public section

/-! # Correctly framed binary formulas, including variable zero -/

namespace SAP.Lower.Tape.UG
open OAI.UniqueGamesTheorem OAI.UniqueGamesTheorem.BinaryEncoding
open Cslib.Encoding Cslib.Logic.PL

def emitLit (x : Lit) := x.2 :: delimit x.1.bits
def emitRow (t : Triple) := true :: (emitLit t.1 ++ emitLit t.2.1 ++ emitLit t.2.2)
def emit (ts : List Triple) := ts.flatMap emitRow ++ [false]
def binary (φ : CNF ℕ) := emit (φ.flatMap convert)

theorem read_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits];rfl
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn,bitsValue,ih]

theorem read_frame (w tail : List Bool) :
    parseFrame (delimit w ++ tail) = some (w,tail) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp [delimit_cons,parseFrame,ih]

theorem read_name (n : ℕ) (tail : List Bool) :
    parseName (delimit n.bits ++ tail) = some (n,tail) := by
  simp [parseName,read_frame,read_bits]

theorem read_literal (x : Lit) (tail : List Bool) :
    parseLiteral (emitLit x ++ tail) = some (literal x,tail) := by
  simp [emitLit,parseLiteral,read_name,literal]

theorem read_row (t : Triple) (tail : List Bool) :
    parseClause (emitLit t.1 ++ (emitLit t.2.1 ++ (emitLit t.2.2 ++ tail))) =
      some (triple t,tail) := by
  simp [parseClause,read_literal,triple]

theorem read_emit (ts : List Triple) (n : ℕ) (h : ts.length < n) :
    parseClauses n (emit ts) = some (ts.map triple,[]) := by
  induction ts generalizing n with
  | nil => cases n with
    | zero => omega
    | succ => rfl
  | cons t ts ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he : emit (t :: ts) =
          true :: (emitLit t.1 ++ emitLit t.2.1 ++ emitLit t.2.2 ++ emit ts) := by
        simp [emit,emitRow,List.append_assoc]
      have hh := ih n (by rw [List.length_cons] at h;omega)
      simp [he,parseClauses,read_row,hh]

theorem emit_len (ts : List Triple) : ts.length ≤ (emit ts).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [emit,emitRow,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem decode (φ : CNF ℕ) : decodeFormula (binary φ) = some (formula φ) := by
  unfold binary decodeFormula
  rw [read_emit _ _ (Nat.lt_succ_of_le (emit_len _))]
  simp [formula]

theorem binary_spec (φ : CNF ℕ) :
    BinaryLanguage.language (binary φ) ↔ φ ∈ Cslib.Complexity.ThreeSAT := by
  simp [BinaryLanguage.language,decode,formula_spec]

end SAP.Lower.Tape.UG
