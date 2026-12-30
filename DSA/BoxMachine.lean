/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxPack
public import DSA.PeakMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

@[expose] public section

/-!
# Bit cost of computing height bands

Only the dyadic exponent is unary. Denominators, accuracy parameters,
and height ratios may be large and are kept in binary. The total machine
operates on all rational records, including records that do not represent
valid requests.
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Algorithm

theorem floor_time : ComputableInPolyTime (fun x : ℚ => ⌊x⌋₊) encRat encNat :=
  intBin_toNat.comp rat_floor

theorem ceil_time : ComputableInPolyTime (fun x : ℚ => ⌈x⌉₊) encRat encNat :=
  intBin_toNat.comp (intBin_neg.comp (rat_floor.comp rat_neg))

theorem log_time : ComputableInPolyTime Nat.log2 encNat encUnary := by
  convert unary_sub.comp (binary_size.prod (const 1)) using 1
  exact funext Nat.log2_eq_size_sub_one

theorem order_time : ComputableInPolyTime order encRat encNat :=
  ceil_time.comp (rat_div' (const 32) id')

theorem rho_time : ComputableInPolyTime rho encRat encRat :=
  rat_div' id' (rat_mul' (const (2*10^13)) (rat_pow' (rat_natCast.comp order_time) (const 7)))

theorem level_time : ComputableInPolyTime (fun p : ℚ × ℚ => level p.1 p.2)
    (encProd encRat encRat) encUnary :=
  log_time.comp (floor_time.comp rat_div)

theorem block_time : ComputableInPolyTime (fun p : ℕ × ℚ => block p.1 p.2)
    (encProd encNat encRat) encRat :=
  rat_mul' (rat_mul' (const 2) (rat_natCast.comp (fst _ _))) (snd _ _)

abbrev Request := (ℕ × ℚ) × ℚ
def requestCode := encProd (encProd encNat encRat) encRat

theorem denominator_time : ComputableInPolyTime
    (fun p : Request => denominator p.1.1 p.1.2 p.2) requestCode encNat :=
  floor_time.comp (rat_div' (block_time.comp (fst _ _))
    (rat_mul' (rat_pow' (const 2) (level_time.comp
      (((snd _ _).comp (fst _ _)).prod (snd _ _)))) (snd _ _)))

abbrev Band := ℕ × ℕ × ℚ
def bandCode := encProd encNat (encProd encUnary encRat)

def band (r : Request) : Band :=
  let k := denominator r.1.1 r.1.2 r.2
  let j := level r.1.2 r.2
  (k,j,width r.1.1 r.1.2 k j)

theorem band_time : ComputableInPolyTime band requestCode bandCode := by
  have hj : ComputableInPolyTime (fun r : Request => level r.1.2 r.2) requestCode encUnary :=
    level_time.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  exact denominator_time.prod (hj.prod (rat_div'
    (rat_div' (block_time.comp (fst _ _)) (rat_natCast.comp denominator_time))
    (rat_pow' (const 2) hj)))

def key (a C : ℚ) := (order a,rho a*C)

theorem key_time : ComputableInPolyTime (fun p : ℚ × ℚ => key p.1 p.2)
    (encProd encRat encRat) (encProd encNat encRat) :=
  (order_time.comp (fst _ _)).prod (rat_mul' (rho_time.comp (fst _ _)) (snd _ _))

abbrev LocalData := (ℚ × ℚ) × List Row
def localCode := encProd (encProd encRat encRat) (encList rowCode)

def prepare (p : LocalData) := p.2.map fun r => band (key p.1.1 p.1.2,r.2.2)

theorem prepare_time : ComputableInPolyTime prepare localCode (encList bandCode) := by
  have h : ComputableInPolyTime (fun q : (ℕ × ℚ) × Row => band (q.1,q.2.2.2))
      (encProd (encProd encNat encRat) rowCode) bandCode :=
    band_time.comp ((fst _ _).prod
      ((snd encRat encRat).comp ((snd encRat (encProd encRat encRat)).comp (snd _ _))))
  exact mapWith h (key_time.comp (fst _ _)) (snd _ _)

theorem prepare_rows {n : ℕ} (X : Instance (Fin n)) (a C : ℚ) :
    prepare ((a,C),rows X) = List.ofFn fun i => band (key a C,X.height i) := by
  rw [prepare,rows,List.map_ofFn]
  rfl

theorem prepare_correct {n : ℕ} (X : Instance (Fin n)) {a C : ℚ}
    (ha : 0 < a) (h1 : a ≤ 1) (hx : ∀ i, X.height i ≤ rho a*C) :
    ∀ i, let d := band (key a C,X.height i)
         2*order a ≤ d.1 ∧ d.1 < 4*order a ∧
         X.height i ≤ d.2.2 ∧ d.2.2 ≤ inflation (order a) * X.height i := by
  intro i
  exact round_spec (by have := order_ge ha h1; omega) (X.pos i) (hx i)

def localDecoder : Decoder localCode := (Decoder.rat.pair Decoder.rat).pair rowDecoder.list

def prepareTape (w : Tape) := encList bandCode (prepare (localDecoder.decode w))

theorem prepareTape_input {n : ℕ} (X : Instance (Fin n)) (a C : ℚ) :
    prepareTape (localCode ((a,C),rows X)) =
      encList bandCode (List.ofFn fun i => band (key a C,X.height i)) := by
  rw [prepareTape,localDecoder.decode_enc,prepare_rows]

theorem prepareTape_time : ComputableInPolyTime prepareTape encBits encBits :=
  (prepare_time.comp localDecoder.computableInPolyTime).of_enc_eq fun _ => rfl

end DSA.Machine.Boxing
