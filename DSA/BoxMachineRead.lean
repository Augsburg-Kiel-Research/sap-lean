/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachineMedianSpec

@[expose] public section

/-!
# Reading a coloring table in a prescribed order
-/

namespace DSA.Machine.Boxing
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Algorithm

def read (a : List Entry) (i : Item) :=
  (((a.filter fun e => decide (e.1 = i)).map Prod.snd).headD 0)

def align (a : List Entry) (xs : List Item) := xs.map fun i => (i,read a i)

theorem read_time : ComputableInPolyTime (fun p : List Entry × Item => read p.1 p.2)
    (encProd (encList entryCode) itemCode) encUnary := by
  have he : ComputableInPolyTime (fun p : Item × Entry => decide (p.2.1 = p.1))
      (encProd itemCode entryCode) encBool := decide_eq' (snd _ _).fst' (fst _ _)
  have ht := filterWith he (snd (encList entryCode) itemCode) (fst _ _)
  exact listHeadDWithInput ((ComputableInPolyTime.map (snd itemCode encUnary)).comp ht) (const 0)

theorem align_time : ComputableInPolyTime (fun p : Call => align p.1 p.2)
    callCode (encList entryCode) :=
  mapWith ((snd _ _).prod read_time) (fst _ _) (snd _ _)

theorem read_or (a : List Entry) (i : Item) :
    (i,read a i) ∈ a ∨ read a i = 0 := by
  let ys := ((a.filter fun e => decide (e.1 = i)).map Prod.snd)
  have he : read a i = ys.headD 0 := rfl
  by_cases hn : ys = []
  · exact Or.inr (by rw [he,hn]; rfl)
  have hm : read a i ∈ ys := by
    rw [he]
    generalize hy : ys = zs at hn ⊢
    cases zs with
    | nil => contradiction
    | cons j zs => exact List.mem_cons_self ..
  obtain ⟨⟨j,r⟩,hj,hr⟩ := List.mem_map.mp hm
  obtain ⟨hj,h⟩ := List.mem_filter.mp hj
  change r = read a i at hr
  have hi : j = i := of_decide_eq_true h
  exact Or.inl (by rwa [← hr,← hi])

theorem read_spec {ι : Type} {X : Instance ι} {tag : ι ↪ ℕ} {a : List Entry}
    {xs : List ι} {c : ι → ℕ} (h : records X tag xs c a) {i : ι} (hi : i ∈ xs) :
    read a (item X tag i) = c i := by
  let ys := ((a.filter fun e => decide (e.1 = item X tag i)).map Prod.snd)
  have hm : c i ∈ ys := List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨(h _).mpr ⟨i,hi,rfl⟩,decide_eq_true rfl⟩,rfl⟩
  have he : read a (item X tag i) ∈ ys := by
    change ys.headD 0 ∈ ys
    generalize hy : ys = zs at hm ⊢
    cases zs with
    | nil => contradiction
    | cons j zs => exact List.mem_cons_self ..
  obtain ⟨p,hp,hr⟩ := List.mem_map.mp he
  obtain ⟨hp,he⟩ := List.mem_filter.mp hp
  obtain ⟨j,_,rfl⟩ := (h p).mp hp
  have hij := tag.injective (congrArg Prod.snd (of_decide_eq_true he))
  subst j
  exact hr.symm

theorem draw_bound (f : List ℕ) (xs : List Item) (i : Item) :
    read (draw (f,xs)) i ≤ f.length + xs.length := by
  let ys := (sorted xs).reverse
  have hh (zs : List Item) : ∀ a : List Entry, ∀ done, done ++ zs = ys →
      invariant (f,xs) done a → invariant (f,xs) ys (zs.foldl (update f) a) := by
    induction zs with
    | nil => intro a done he hi; simpa [← he] using hi
    | cons j zs ih =>
      intro a done he hi
      have hp : done ++ [j] <+: ys := ⟨zs,by simpa using he⟩
      exact ih _ (done ++ [j]) (by simpa using he) (invariant_step (f,xs) done a j hp hi)
  have ha : invariant (f,xs) ys (draw (f,xs)) := hh ys [] [] rfl (by simp [invariant])
  rcases read_or (draw (f,xs)) i with h | h
  · have hb := (ha.2 _ h).2
    simpa [ys,sorted] using hb
  · rw [h]; omega

end DSA.Machine.Boxing
