/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeSampleSpec

@[expose] public section

/-! # Computing copies and their ranks from the test list -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Entry := ℕ × ℕ
def entryCode := encProd encUnary encUnary

def columns (qs : TestsList) : List Entry :=
  qs.zipIdx.flatMap fun q => q.1.map fun p => (p,q.2)

def padRows (a m : ℕ) (xs : List Entry) : List Entry :=
  (cross (List.range a) xs).map fun z => (z.2.1,z.2.2 + m*z.1)

def expand (D : ℕ) (xs : List Entry) : List Entry :=
  (cross (List.range D) xs).map fun z => (z.2.1*D+z.1,z.1 + D*z.2.2 + 1)

def cmp (a b : Entry) := decide (a.1 ≤ b.1)
def ordered (D : ℕ) (xs : List Entry) := (expand D xs).mergeSort cmp

def compile (k : ℕ) (qs : TestsList) : Data :=
  let n := 4*qs.length
  let n₀ := 7*k*n
  let D := n₀^2
  (n₀*D,7*k*qs.length*D,2*k*n,D,(ordered D (padRows (7*k) qs.length (columns qs))).map Prod.snd)

theorem columns_time : ComputableInPolyTime columns testsCode (encList entryCode) :=
  flatMapWithInput (f := fun _ (q : List ℕ × ℕ) => q.1.map (fun p => (p,q.2))) (zipIdx (encList encUnary))
    (mapWith (f := fun q : ℕ × ℕ => (q.2,q.1)) ((snd _ _).prod (fst _ _))
      (snd _ _).snd' (snd _ _).fst')

variable {α : Type} {E : α ↪ List Bool} {xs : α → List Entry} {m D : α → ℕ}

theorem padRows_time (a : ℕ) (hm : ComputableInPolyTime m E encUnary)
    (hx : ComputableInPolyTime xs E (encList entryCode)) :
    ComputableInPolyTime (fun z => padRows a (m z) (xs z)) E (encList entryCode) :=
  mapWith (f := fun p : ℕ × ℕ × Entry => (p.2.2.1,p.2.2.2+p.1*p.2.1))
    (by unfold entryCode;fun_prop) hm (cross_time (A := encUnary) (const (List.range a)) hx)

theorem expand_time (hD : ComputableInPolyTime D E encUnary)
    (hx : ComputableInPolyTime xs E (encList entryCode)) :
    ComputableInPolyTime (fun z => expand (D z) (xs z)) E (encList entryCode) :=
  mapWith (f := fun p : ℕ × ℕ × Entry => (p.2.2.1*p.1+p.2.1,p.2.1+p.1*p.2.2.2+1))
    (by unfold entryCode;fun_prop) hD (cross_time (range.comp hD) hx)

theorem ordered_time (hD : ComputableInPolyTime D E encUnary)
    (hx : ComputableInPolyTime xs E (encList entryCode)) :
    ComputableInPolyTime (fun z => ordered (D z) (xs z)) E (encList entryCode) :=
  mergeSortWithInput (r := fun _ (a b : Entry) => a.1 ≤ b.1) (expand_time hD hx)
    (by unfold encCapturedComparison entryCode;fun_prop)
    (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)

theorem compile_time (k : ℕ) : ComputableInPolyTime (compile k) testsCode dataCode := by
  have hm := length_list' (id' (encIn := testsCode))
  have hn := unary_mul' (const 4) hm
  have ha := unary_mul' (const (7*k)) hn
  have hD := power_time ha 2
  have ho := ordered_time hD (padRows_time (7*k) hm columns_time)
  exact (unary_mul' ha hD).prod ((unary_mul' (unary_mul' (const (7*k)) hm) hD).prod
    ((unary_mul' (const (2*k)) hn).prod
      (hD.prod ((ComputableInPolyTime.map (snd _ _)).comp ho))))

end SAP.Lower.Tape
