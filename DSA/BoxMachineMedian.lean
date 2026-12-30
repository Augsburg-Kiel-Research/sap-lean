/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineStack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

/-!
# Visiting the median-mark tree

Use a depth-first stack. Each nonempty node consumes one mark and
creates exactly two children, including empty children. Thus a counter
of length twice the number of marks plus one suffices.
-/

namespace DSA.Machine.Boxing.Median
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Task := Params × List ℚ × List Item
def code := encProd paramsCode (encProd (encList encRat) (encList itemCode))

def pivot (ms : List ℚ) := (ms.drop (ms.length/2)).headD 0

def atTime (t : ℚ) (i : Item) := decide (i.1.1 ≤ t) && decide (t < i.1.2.1)

def left (t : ℚ) (i : Item) := decide (i.1.2.1 ≤ t)

def children (p : Task) : List Task :=
  if p.2.1.isEmpty then [] else
    let ms := p.2.1
    let t := pivot ms
    let ys := p.2.2.filter (fun i => !atTime t i)
    [(p.1,ms.take (ms.length/2),ys.filter (left t)),
     (p.1,(ms.drop (ms.length/2)).tail,ys.filter (fun i => !left t i))]

def work (p : Task) : Group :=
  if p.2.1.isEmpty then ([],[]) else group (p.1,p.2.2.filter (atTime (pivot p.2.1)))

def count (p : Task) := 2*p.2.1.length + 1

def collect (gs : List Group) : Group := (gs.flatMap Prod.fst,gs.flatMap Prod.snd)

def execute (p : Task) := collect (Stack.visit children work count p)

theorem pivot_time : ComputableInPolyTime pivot (encList encRat) encRat :=
  listHeadDWithInput (listDropWithInput id' (unary_div.comp ((length encRat).prod (const 2))))
    (const 0)

theorem atTime_time : ComputableInPolyTime (fun p : ℚ × Item => atTime p.1 p.2)
    (encProd encRat itemCode) encBool := by
  unfold atTime itemCode rowCode
  fun_prop

theorem left_time : ComputableInPolyTime (fun p : ℚ × Item => left p.1 p.2)
    (encProd encRat itemCode) encBool := by
  unfold left itemCode rowCode
  fun_prop

theorem children_time : ComputableInPolyTime children code (encList code) := by
  have hp := id' (encIn := code)
  have hm := hp.snd'.fst'
  have hn := unary_div.comp (((length encRat).comp hm).prod (const 2))
  have ht := pivot_time.comp hm
  have hy := filterWith (bool_not.comp atTime_time) ht hp.snd'.snd'
  have hl := hp.fst'.prod ((listTakeWithInput hm hn).prod (filterWith left_time ht hy))
  have hr := hp.fst'.prod (((listTail encRat).comp (listDropWithInput hm hn)).prod
    (filterWith (bool_not.comp left_time) ht hy))
  exact ((listIsEmpty (encA := encRat)).comp hm).ite (const [])
    ((cons code).comp (hl.prod ((cons code).comp (hr.prod (const [])))))

theorem work_time : ComputableInPolyTime work code groupCode := by
  have hp := id' (encIn := code)
  have hm := hp.snd'.fst'
  have hg := filterWith atTime_time (pivot_time.comp hm) hp.snd'.snd'
  exact ((listIsEmpty (encA := encRat)).comp hm).ite (const ([],[]))
    (group_time.comp (hp.fst'.prod hg))

theorem count_time : ComputableInPolyTime count code encUnary := by
  have hp := id' (encIn := code)
  exact unary_succ.comp (unary_mul.comp ((const 2).prod ((length encRat).comp hp.snd'.fst')))

theorem collect_time : ComputableInPolyTime collect (encList groupCode) groupCode := by
  have h := snd encBool groupCode
  exact (flatMapWith h.fst' (const false) id').prod (flatMapWith h.snd' (const false) id')

theorem child_size (p : Task) : ∀ q ∈ children p, Stack.bits code q ≤ Stack.bits code p := by
  suffices ∀ (ms : List ℚ) (xs : List Item),
      ms.Sublist p.2.1 → xs.Sublist p.2.2 →
      Stack.bits code (p.1,ms,xs) ≤ Stack.bits code p by
    intro q hq
    unfold children at hq
    split at hq
    · contradiction
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact this _ _ (List.take_sublist _ _) (List.filter_sublist.trans List.filter_sublist)
    · exact this _ _ ((List.tail_sublist _).trans (List.drop_sublist _ _))
        (List.filter_sublist.trans List.filter_sublist)
  intro ms xs hm hx
  simp only [Stack.bits,code,length_encProd]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Stack.sublist_size encRat hm)) _) (Stack.sublist_size itemCode hx)) _

theorem execute_time : ComputableInPolyTime execute code groupCode :=
  collect_time.comp (Stack.visit_time children_time work_time count_time
    (fun p q => Stack.bits code q ≤ Stack.bits code p) (fun _ => le_rfl)
    (fun _ p h q hq => (child_size p q hq).trans h) PolyBounded.self (fun _ _ h => h))

end DSA.Machine.Boxing.Median
