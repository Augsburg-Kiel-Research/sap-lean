/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTape

@[expose] public section

/-! # Turning the ordered ranks into a list of encoded tasks -/

namespace SAP.Lower.Tape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

inductive Kind where
  | upper | lower | upperComplement | lowerComplement
  | g | h | a | bar | startGuard | endGuard | reward | early | late
  deriving DecidableEq

def kinds : List Kind := [.upper,.lower,.upperComplement,.lowerComplement,
  .g,.h,.a,.bar,.startGuard,.endGuard,.reward,.early,.late]

def count (n m P : ℕ) : Kind → ℕ
  | .upper | .lower | .upperComplement | .lowerComplement => 1
  | .g | .h | .a => n
  | .bar | .startGuard | .endGuard => n-1
  | .reward => m*3
  | .early | .late => P

def pack (n a b : ℕ) (h p : ℚ) : Row := (a,b,(heightScale n:ℚ)*h,(profitScale:ℚ)*p)

def item (kind : Kind) (d : Data) (i : ℕ) : Row :=
  let n := d.1
  let m := d.2.1
  let D := d.2.2.2.1
  let rank := d.2.2.2.2.getD i 0
  match kind with
  | .upper => pack n 0 (3*n+m+2) (Gadget.anchor n) (u*n)
  | .lower => pack n (2*n) (4*n+m+2) (Gadget.anchor n) (u*n+3)
  | .upperComplement => pack n 0 1 (Gadget.anchor n + width n 1 n) (v*n)
  | .lowerComplement => pack n (4*n+m+1) (4*n+m+2) (Gadget.anchor n + width n 1 n) (v*n)
  | .g => pack n (2*i+1) (2*n+i+1) (initial n (i+1)) 1
  | .h => pack n (2*i+1) (3*n+rank) (initial n (i+1)) 1
  | .a => pack n (2*n+i+1) (3*n+m+1) (2*initial n (i+1)-payHeight n rank) 1
  | .bar => pack n (2*i+2) (3*n+m+3+i) (divider n) 1
  | .startGuard => pack n (2*i+2) (2*i+3) (Gadget.anchor n + width n (i+2) n) 1
  | .endGuard => pack n (3*n+m+2+i) (3*n+m+3+i) (Gadget.anchor n + width n 1 (i+1)) 1
  | .reward => pack n (3*n+i/3+1) (3*n+m+1) (payHeight n (i/3+1)) 1
  | .early => pack n (3*n+m) (3*n+m+2) D ((D:ℚ)-1+slope*D/2)
  | .late => pack n (3*n+m+1) (3*n+m+2) D (-1+slope*D/2)

def sectionRows (d : Data) (k : Kind) := (List.range (count d.1 d.2.1 d.2.2.1 k)).map (item k d)
def cap (n : ℕ) := (heightScale n:ℚ) * (2*Gadget.anchor n + width n 1 n)
def output (d : Data) : Output := (cap d.1,kinds.flatMap (sectionRows d))

@[fun_prop] theorem pack_time {α : Type} {E : α ↪ List Bool} {a b n : α → ℕ} {h p : α → ℚ}
    (hn : ComputableInPolyTime n E encUnary) (ha : ComputableInPolyTime a E encUnary)
    (hb : ComputableInPolyTime b E encUnary) (hh : ComputableInPolyTime h E encRat)
    (hp : ComputableInPolyTime p E encRat) :
    ComputableInPolyTime (fun x => pack (n x) (a x) (b x) (h x) (p x)) E rowCode :=
  (cast_time ha).prod ((cast_time hb).prod ((rat_mul' (cast_time (hscale_time hn)) hh).prod
    (rat_mul' (const (profitScale:ℚ)) hp)))

@[fun_prop] theorem getD_time {α : Type} {E : α ↪ List Bool} {L : α → List ℕ} {a : α → ℕ}
    (hl : ComputableInPolyTime L E (encList encUnary)) (ha : ComputableInPolyTime a E encUnary) :
    ComputableInPolyTime (fun x => (L x).getD (a x) 0) E encUnary :=
  listGetDWithInput hl ha 0

theorem count_time (k : Kind) :
    ComputableInPolyTime (fun d : Data => count d.1 d.2.1 d.2.2.1 k) dataCode encUnary := by
  cases k <;> unfold count dataCode <;> fun_prop

theorem item_time (k : Kind) :
    ComputableInPolyTime (fun p : Data × ℕ => item k p.1 p.2)
      (encProd dataCode encUnary) rowCode := by
  cases k <;> simp only [item,dataCode] <;> fun_prop

theorem sectionRows_time (k : Kind) : ComputableInPolyTime (fun d => sectionRows d k)
    dataCode (encList rowCode) :=
  listTabulate (g := item k) (count_time k) (item_time k)

theorem rows_time (ks : List Kind) : ComputableInPolyTime (fun d => ks.flatMap (sectionRows d))
    dataCode (encList rowCode) := by
  induction ks with
  | nil => exact const []
  | cons k ks ih => exact (listAppend rowCode).comp ((sectionRows_time k).prod ih)

theorem output_time : ComputableInPolyTime output dataCode outputCode := by
  exact ComputableInPolyTime.prod (f := fun d : Data => cap d.1)
    (by unfold cap dataCode;fun_prop) (rows_time kinds)

end SAP.Lower.Tape
