/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineModel
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section

/-!
# A polynomial machine for one denominator

The machine visits levels in decreasing order. It retains only groups
of original records and one list of colors, with a length guard on
malformed inputs. The bound is cubic in the encoded source size plus
the largest dyadic exponent.
-/

namespace DSA.Machine.Boxing.Layers
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box DSA.Box.Algorithm

abbrev Problem := (ℕ × ℚ) × ℕ × Item × List Item
abbrev problemCode := encProd (encProd encNat encRat)
  (encProd encNat (encProd itemCode (encList itemCode)))

def depthOf (p : Problem) := (p.2.2.2.map (fun i => level p.1.2 i.1.2.2)).foldr max 0

def cap (p : Problem) := (encList itemCode p.2.2.2).length + (depthOf p + 1)

def limit (n : ℕ) := 2 * (n * (2 * (n * (2*n+1)) + 1)) + 1 + n * (2*n+1)

def injectBand (p : Problem) (z : State) (j : ℕ) : State :=
  let now := p.2.2.2.filter fun i => decide (level p.1.2 i.1.2.2 = j)
  let b := if j = 0 then p.2.1 else 2
  advance b (accuracy p.1.1 j) p.2.2.1 (addNew z now)

def tick (p : Problem) (z : State) (j : ℕ) : State :=
  let next := injectBand p z j
  if (stateCode next).length ≤ limit (cap p) then next else ([],[])

def carryRun (p : Problem) (z : State) (n : ℕ) :=
  (List.range (n+1)).reverse.foldl (tick p) z

def run (p : Problem) := carryRun p ([],[]) (depthOf p)

theorem exponent_time : ComputableInPolyTime (fun p : ℚ × Item => level p.1 p.2.1.2.2)
    (encProd encRat itemCode) encUnary :=
  level_time.comp ((fst _ _).prod (snd _ _).fst'.snd'.snd')

theorem depthOf_time : ComputableInPolyTime depthOf problemCode encUnary := by
  have hp := id' (encIn := problemCode)
  have he := mapWith exponent_time hp.fst'.snd' hp.snd'.snd'.snd'
  apply ((unary_foldl_max 0).comp ((listReverse _).comp he)).of_enc_eq
  intro p
  simp only [Function.comp_apply,List.foldl_reverse,depthOf]
  simp [max_comm]

theorem cap_time : ComputableInPolyTime cap problemCode encUnary := by
  have h := (id' (encIn := problemCode)).snd'.snd'.snd'
  exact unary_add' ((encoding_length _).comp h) (unary_succ.comp depthOf_time)

theorem limit_time : ComputableInPolyTime limit encUnary encUnary := by
  unfold limit
  fun_prop

theorem addNew_time : ComputableInPolyTime (fun p : State × List Item => addNew p.1 p.2)
    (encProd stateCode (encList itemCode)) stateCode := by
  have hz := fst stateCode (encList itemCode)
  have hs := ComputableInPolyTime.map ((cons itemCode).comp (id'.prod (const [])))
  exact ((listAppend _).comp (hz.fst'.prod (hs.comp (snd _ _)))).prod hz.snd'

abbrev tickCode := encProd (encProd problemCode stateCode) encUnary

theorem injectBand_time : ComputableInPolyTime
    (fun p : (Problem × State) × ℕ => injectBand p.1.1 p.1.2 p.2) tickCode stateCode := by
  have ht := id' (encIn := tickCode)
  have hp := ht.fst'.fst'
  have hj := ht.snd'
  have he : ComputableInPolyTime
      (fun p : (ℚ × ℕ) × Item => decide (level p.1.1 p.2.1.2.2 = p.1.2))
      (encProd (encProd encRat encUnary) itemCode) encBool :=
    decide_eq' (exponent_time.comp ((fst _ _).fst'.prod (snd _ _))) (fst _ _).snd'
  have hnow := filterWith he (hp.fst'.snd'.prod hj) hp.snd'.snd'.snd'
  have hb := (decide_eq' hj (const 0)).ite_decide hp.snd'.fst' (const 2)
  have hs := binary_mul.comp (hp.fst'.fst'.prod (binary_pow'
    (unary_to_binary.comp (unary_succ.comp hj)) (const 2)))
  exact advance_time.comp ((hb.prod hs).prod (hp.snd'.snd'.fst'.prod
    (addNew_time.comp (ht.fst'.snd'.prod hnow))))

theorem tick_time : ComputableInPolyTime
    (fun p : (Problem × State) × ℕ => tick p.1.1 p.1.2 p.2) tickCode stateCode := by
  have ht := id' (encIn := tickCode)
  have hg := limit_time.comp (cap_time.comp ht.fst'.fst')
  have h := (unary_le' ((encoding_length stateCode).comp injectBand_time) hg).ite_decide
    injectBand_time (const ([],[]))
  apply h.of_enc_eq
  intro p
  simp only [Function.comp_apply,tick]

theorem run_time : ComputableInPolyTime run problemCode stateCode := by
  have hj := (listReverse _).comp (range.comp (unary_succ.comp depthOf_time))
  have hs : PolyBounded (fun p => (problemCode p).length) (fun p => limit (cap p)) :=
    (limit_time.comp cap_time).polyBounded_length.mono fun p => by simp [encUnary_apply]
  have h₀ (p : Problem) : (stateCode ([],[])).length ≤ limit (cap p) := by
    change 1 ≤ _
    unfold limit
    omega
  let inv := fun (p : Problem) (_ : List ℕ) (z : State) => (stateCode z).length ≤ limit (cap p)
  refine (foldlWith_spec (step := tick) id' hj (const ([],[])) tick_time inv h₀ ?_ hs
    (fun _ _ _ _ h => h)).1
  intro p done z j _ _
  unfold inv tick
  dsimp only
  split
  · assumption
  · exact h₀ p

end DSA.Machine.Boxing.Layers
