/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineAssign

@[expose] public section

/-!
# Splitting the rows at temporal holes in polynomial time
-/

namespace DSA.Machine.Boxing.Holes
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime DSA.Box.Algorithm

def hole (xs : List Item) (t : ℚ) :=
  (xs.any (fun i => decide (i.1.1 ≤ t)) && xs.any (fun i => decide (t < i.1.2.1))) &&
    !xs.any (Median.atTime t)

def cuts (xs : List Item) := (xs.map (fun i => i.1.2.1)).filter (hole xs)

def children (xs : List Item) :=
  let ts := cuts xs
  let m := ts.headD 0
  if ts.isEmpty then [] else [xs.filter (Median.left m),xs.filter (fun i => !Median.left m i)]

def work (xs : List Item) :=
  if xs.isEmpty || !(cuts xs).isEmpty then [] else [xs]

def count (xs : List Item) := 2*xs.length+1

def split (xs : List Item) := (Stack.visit children work count xs).flatten

theorem hole_time : ComputableInPolyTime (fun p : List Item × ℚ => hole p.1 p.2)
    (encProd (encList itemCode) encRat) encBool := by
  have ht := snd (encList itemCode) encRat
  have hs := fst (encList itemCode) encRat
  have start : ComputableInPolyTime (fun p : ℚ × Item => decide (p.2.1.1 ≤ p.1))
      (encProd encRat itemCode) encBool := rat_le' (snd _ _).fst'.fst' (fst _ _)
  have stop : ComputableInPolyTime (fun p : ℚ × Item => decide (p.1 < p.2.1.2.1))
      (encProd encRat itemCode) encBool := rat_lt' (fst _ _) (snd _ _).fst'.snd'.fst'
  exact bool_and' (bool_and' (anyWith start ht hs) (anyWith stop ht hs))
    (bool_not.comp (anyWith Median.atTime_time ht hs))

theorem cuts_time : ComputableInPolyTime cuts (encList itemCode) (encList encRat) :=
  filterWith hole_time id' (ComputableInPolyTime.map (id' (encIn := itemCode)).fst'.snd'.fst')

theorem children_time :
    ComputableInPolyTime children (encList itemCode) (encList (encList itemCode)) := by
  have ht := listHeadDWithInput cuts_time (const 0)
  have hl := filterWith Median.left_time ht id'
  have hr := filterWith (bool_not.comp Median.left_time) ht id'
  exact ((listIsEmpty (encA := encRat)).comp cuts_time).ite (const [])
    ((cons _).comp (hl.prod ((cons _).comp (hr.prod (const [])))))

theorem work_time : ComputableInPolyTime work (encList itemCode) (encList (encList itemCode)) :=
  (bool_or' (listIsEmpty (encA := itemCode))
    (bool_not.comp ((listIsEmpty (encA := encRat)).comp cuts_time))).ite
    (const []) ((cons _).comp (id'.prod (const [])))

theorem split_time : ComputableInPolyTime split (encList itemCode) (encList (encList itemCode)) := by
  have hc : ComputableInPolyTime count (encList itemCode) encUnary :=
    unary_succ.comp (unary_mul.comp ((const 2).prod (length itemCode)))
  apply (flatten _).comp
  apply Stack.visit_time children_time work_time hc (fun x y => y.Sublist x)
    List.Sublist.refl _ PolyBounded.self (fun _ _ h => Stack.sublist_size _ h)
  intro x y h z hz
  unfold children at hz
  dsimp only at hz
  split at hz
  · contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl <;> exact List.filter_sublist.trans h

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ)

theorem cuts_eq (xs : List ι) :
    (cuts (xs.map (item X tag))).head? = cut X xs := by
  rw [cuts,List.head?_filter,List.map_map,cut]
  have he : hole (xs.map (item X tag)) = Box.Algorithm.hole X xs := by
    funext t
    simp only [hole,Box.Algorithm.hole,Box.hull,List.any_map,Function.comp_def,Median.active_item]
    rfl
  rw [he]
  rfl

theorem leaf {xs : List ι} (h : cut X xs = none) :
    children (xs.map (item X tag)) = [] ∧
    work (xs.map (item X tag)) = if xs.isEmpty then [] else [xs.map (item X tag)] := by
  have hh := List.head?_eq_none_iff.mp ((cuts_eq X tag xs).trans h)
  simp [children,work,hh]

theorem fork {xs : List ι} {m : ℚ} (h : cut X xs = some m) :
    children (xs.map (item X tag)) =
      [(xs.filter (Box.before X m)).map (item X tag),
       (xs.filter fun i => !Box.before X m i).map (item X tag)] ∧
    work (xs.map (item X tag)) = [] := by
  have hh := (cuts_eq X tag xs).trans h
  have hn : (cuts (xs.map (item X tag))).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (fun he => by rw [he] at hh; contradiction)
  simp only [children,work,List.headD_eq_head?_getD,hh,hn,Bool.false_eq_true,↓reduceIte,
    List.filter_map,Function.comp_def]
  exact ⟨rfl,by simp⟩

theorem traversal (root : List Item) (n : ℕ) {xs : List ι} (hx : xs ≠ [])
    (hlen : xs.length ≤ n) (tail : List (List Item)) (prev : List (List (List Item))) :
    ∃ k ≤ 2*xs.length-1, ∃ l,
      Stack.run children work root k (xs.map (item X tag)::tail,prev) = (tail,prev ++ l) ∧
      l.flatten = (pieces X n xs).map (List.map (item X tag)) := by
  induction n generalizing xs tail prev with
  | zero => exact (hx (by simpa using hlen)).elim
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons i l =>
      let ys := i::l
      rw [pieces]
      dsimp only
      cases he : cut X (i::l) with
      | none =>
        obtain ⟨hc,hw⟩ := leaf X tag he
        refine ⟨1,by simp; omega,[[ys.map (item X tag)]],?_,by simp [ys]⟩
        rw [Stack.run_cons,hc,hw]
        rfl
      | some m =>
        obtain ⟨hc,hw⟩ := fork X tag he
        obtain ⟨hh,ha⟩ := (hole_iff X ys m).mp (List.find?_some he)
        obtain ⟨⟨a,hi,hit⟩,⟨j,hj,hjt⟩⟩ := (Box.hull_iff _ _ _).mp hh
        let p := Box.before X m
        let left := ys.filter p
        let right := ys.filter (fun i => !p i)
        have hi' : a ∈ left := List.mem_filter.mpr
          ⟨hi,decide_eq_true (le_of_not_gt (fun hm => ha ⟨a,hi,hit,hm⟩))⟩
        have hj' : j ∈ right := List.mem_filter.mpr ⟨hj,by simp [p,Box.before,hjt.not_ge]⟩
        have hp : (left ++ right).Perm (i::l) := List.filter_append_perm p _
        have hh' := hp.length_eq
        rw [List.length_append] at hh'
        have h₁ := List.length_pos_of_mem hi'
        have h₂ := List.length_pos_of_mem hj'
        obtain ⟨u,hu,l₁,hl₁,he₁⟩ := ih (List.ne_nil_of_mem hi') (by omega)
          (right.map (item X tag)::tail) (prev ++ [[]])
        obtain ⟨v,hv,l₂,hl₂,he₂⟩ := ih (List.ne_nil_of_mem hj') (by omega) tail
          ((prev ++ [[]]) ++ l₁)
        refine ⟨u+v+1,by omega,[[]] ++ (l₁ ++ l₂),?_,?_⟩
        · rw [Stack.run_cons,hc,hw,Stack.run_add,List.cons_append,List.singleton_append]
          change Stack.run children work root v (Stack.run children work root u
            (left.map (item X tag) :: right.map (item X tag) :: tail,prev ++ [[]])) = _
          rw [hl₁,hl₂,List.append_assoc,List.append_assoc]
        · simp only [List.flatten_append,he₁,he₂,List.map_append,List.flatten_cons,
            List.flatten_nil,List.nil_append]
          rfl

theorem split_spec (xs : List ι) :
    split (xs.map (item X tag)) =
      (pieces X xs.length xs).map (List.map (item X tag)) := by
  by_cases hx : xs = []
  · subst xs
    rfl
  obtain ⟨n,hn,l,hl,he⟩ := traversal X tag (xs.map (item X tag)) xs.length hx le_rfl [] []
  have hk : n ≤ count (xs.map (item X tag)) := by rw [count,List.length_map]; omega
  unfold split Stack.visit
  rw [← Nat.add_sub_of_le hk,Stack.run_add,hl,Stack.run_empty]
  exact he

end DSA.Machine.Boxing.Holes
