/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerTapeLabels

@[expose] public section

/-! # Lists carrying one entry per finite experiment -/

namespace SAP.Lower.Tape
noncomputable section

structure Cover {I X : Type} (f : I → X) (xs : List X) where
  keys : List I
  unique : keys.Nodup
  all : ∀ i, i ∈ keys
  eq : keys.map f = xs

namespace Cover

variable {I J X Y : Type} {f : I → X} {xs : List X}

def index (c : Cover f xs) : Fin c.keys.length ≃ I :=
  Equiv.ofBijective _ ⟨List.nodup_iff_injective_get.mp c.unique,
    fun i => List.mem_iff_get.mp (c.all i)⟩

def addr (c : Cover f xs) : Fin xs.length ≃ I :=
  (finCongr (show xs.length = c.keys.length from (congrArg List.length c.eq.symm).trans (List.length_map f))).trans c.index

theorem read (c : Cover f xs) (i : Fin xs.length) : xs.get i = f (c.addr i) := by
  obtain ⟨keys,h₁,h₂,rfl⟩ := c
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem length [Fintype I] (c : Cover f xs) : xs.length = Fintype.card I := by
  rw [← Fintype.card_congr c.addr,Fintype.card_fin]

def ofFn {n : ℕ} (f : Fin n → X) : Cover f (List.ofFn f) :=
  ⟨List.finRange n,List.nodup_finRange _,fun _ => List.mem_finRange _,List.ofFn_eq_map.symm⟩

def ofRange (n : ℕ) : Cover (fun i : Fin n => i.val) (List.range n) := by
  have he : List.range n = List.ofFn (fun i : Fin n => i.val) := by
    simpa using range_map n id
  rw [he]
  exact ofFn _

def map (c : Cover f xs) (g : X → Y) : Cover (fun i => g (f i)) (xs.map g) :=
  ⟨c.keys,c.unique,c.all,by conv_rhs => rw [←c.eq,List.map_map,Function.comp_def]⟩

def reindex (c : Cover f xs) (e : I ≃ J) (g : J → X) (he : ∀ i, g (e i) = f i) :
    Cover g xs :=
  ⟨c.keys.map e,c.unique.map e.injective,fun j =>
    List.mem_map.mpr ⟨e.symm j,c.all _,e.apply_symm_apply _⟩,
    by rw [List.map_map];exact (List.map_inj_left.mpr (fun i _ => he i)).trans c.eq⟩

def change (c : Cover f xs) (g : I → X) (he : ∀ i, g i = f i) : Cover g xs :=
  c.reindex (Equiv.refl _) g he

def sort (c : Cover f xs) (cmp : X → X → Bool) : Cover f (xs.mergeSort cmp) := by
  let r := fun i j => cmp (f i) (f j)
  have he := List.mergeSort_perm c.keys r
  exact ⟨c.keys.mergeSort r,he.nodup_iff.mpr c.unique,
    fun i => he.mem_iff.mpr (c.all i),
    by
      conv_rhs => rw [←c.eq]
      exact List.map_mergeSort fun _ _ _ _ => rfl⟩

def sigma (c : Cover f xs) {B : I → Type} {g : X → List Y}
    {h : (i : I) → B i → Y} (d : ∀ i, Cover (h i) (g (f i))) :
    Cover (fun z : Sigma B => h z.1 z.2) (xs.flatMap g) := by
  let atKey (i : I) := (d i).keys.map (Sigma.mk i)
  refine ⟨c.keys.flatMap atKey,?_,?_,?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => (d i).unique.map (by intro a b he;simpa using he),
      c.unique.imp ?_⟩
    intro i j hne z hi hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,_,he⟩ := List.mem_map.mp hj
    exact hne (congrArg Sigma.fst he.symm)
  · intro z
    exact List.mem_flatMap.mpr ⟨z.1,c.all _,List.mem_map.mpr ⟨z.2,(d z.1).all _,rfl⟩⟩
  · conv_rhs => rw [←c.eq,List.flatMap_map]
    rw [List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    unfold atKey
    rw [List.map_map]
    exact (d i).eq

def prod (c : Cover f xs) {g : X → List Y} {h : I → J → Y}
    (d : ∀ i, Cover (h i) (g (f i))) : Cover (fun z : I × J => h z.1 z.2) (xs.flatMap g) :=
  (c.sigma (B := fun _ => J) (h := h) d).reindex (Equiv.sigmaEquivProd _ _) _ (fun _ => rfl)

def zip (c : Cover f xs) :
    Cover (fun i => (f i,(c.addr.symm i).val)) xs.zipIdx := by
  have he : xs.zipIdx = List.ofFn (fun i : Fin xs.length => (xs.get i,i.val)) := by
    apply List.ext_getElem <;> simp
  rw [he]
  refine (ofFn _).reindex c.addr _ ?_
  intro i
  rw [Equiv.symm_apply_apply,c.read i]

end Cover
end
end SAP.Lower.Tape
