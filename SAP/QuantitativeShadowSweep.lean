/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeShadowProfile

@[expose] public section

/-!
# One search for all exposed ceiling comparisons

The enlarged instance uses only input heights. Project its answer
to the original labels. For any flush pair, both orientations and
both sides of the comparison are then available simultaneously.
-/
namespace SAP.Quantitative.Rows.Shadow
attribute [local instance] Path.Board.choiceOrder
set_option synthInstance.maxSize 2048
open Finset Cells Path.Sweep
open Copies (side Dominant ceiling ceiling_eq)
variable {ι : Type} {X : Instance ι} {r : Answer ι} {f : ι → Option ι}

theorem lift_flush (hr : Flush X r) : Flush (extend X) (lift r) := by
  refine ⟨lift_valid hr.valid,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact hr.edges _ hj

theorem profile_flush (hf : ∀ i, (f i).elim 0 X.height = (stack X r).addr i)
    (hr : Flush X r) (c : Bool) : Flush (extend X) (profile r c f) := by
  refine ⟨⟨fun _ _ => by exact Rat.cast_nonneg.mpr le_rfl,?_,?_⟩,fun _ _ => Or.inl rfl⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    have hu := (mem_filter.mp hi).1
    rw [support_height hf hr hu,ceiling_eq hr.stacked hu]
    simp only [profile,row,Rat.cast_zero,zero_add,Rat.cast_add]
    exact hr.stacked.top i hu
  · intro i hi j hj ne hm
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hj
    obtain ⟨h₁,e₁⟩ := mem_filter.mp hp
    obtain ⟨h₂,e₂⟩ := mem_filter.mp hq
    have eq := e₁.trans e₂.symm
    rcases hr.distinct h₁ h₂ (fun e => ne (by rw [e])) hm with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
      simp [h,h'] at eq

variable [LinearOrder ι] [Fintype ι] (X) (ok : ι → Bool)

def allow (ok : ι → Bool) (x : Label ι) := ok (get x)

def ordered {α : Type} [LinearOrder α] [Fintype α] (Y : Instance α) :=
  Fixed.schedule Y (univ.sort (· ≤ ·)) (sort_nodup _ _)
    (fun _ => (mem_sort _).mpr (mem_univ _))

def schedule := ordered (extend X)

def cap := project (Path.Sweep.weak (schedule X) (allow ok))

attribute [local irreducible] Path.Sweep.weak

theorem cap_valid : X.Valid (cap X ok) :=
  project_valid (Path.Sweep.weak_valid _ _)

variable {X ok} {s : Finset ι} {y : ι → ℝ} {c : Bool}

theorem explicit_lift {m : ℕ} (T : Schedule (extend X) m) (hr : Flush X r)
    (ho : ∀ i ∈ r.tasks, ok i = false) :
    ExplicitRows T (allow ok) (positions (extend X)) (lift (stack X r)) := by
  refine ⟨lift_valid hr.stacked,?_,?_,fun t _ => few T (r := lift r)
    (fun _ => (lift_flush hr).two (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)) t⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    refine mem_image.mpr ⟨(original j,(stack X r).addr j),mem_product.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rcases stack_source X r j with h | ⟨_,u,_,_,_,h⟩
    · rw [h]; exact mem_insert_self _ _
    · rw [h]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ (original u)))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ho j hj

theorem cap_side (hr : Flush X r) (ho : ∀ i ∈ r.tasks, ok i = false)
    (hp : ∀ i ∈ s, ok i) (hy : Above X (stack X r) s y) (hc : ∀ i ∈ s, Dominant X r c i) :
    X.value r.tasks + X.value s/4096 ≤ X.value (cap X ok).tasks := by
  obtain ⟨f,hf⟩ := supports X r
  have he := profile_flush hf hr c
  have hs : ∀ i ∈ s.map original, allow ok i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact hp _ hj
  have hw := weak_explicit (explicit_lift (schedule X) hr ho) (load hf hr hy c)
    (offered hf hr hy.2.1 hc) hs (fun i _ =>
      width_mem (fun _ => he.two (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)) i)
  rw [cap,project_value]
  unfold lift at hw
  rw [orig_value,orig_value] at hw
  exact hw

theorem cap_bound (hr : Flush X r) (ho : ∀ i ∈ r.tasks, ok i = false)
    (hp : ∀ i ∈ s, ok i) (hy : Above X (stack X r) s y) :
    X.value r.tasks + X.value s/8192 ≤ X.value (cap X ok).tasks := by
  have one (c : Bool) :
      X.value r.tasks + X.value (s.filter (Dominant X r c))/4096 ≤
        X.value (cap X ok).tasks := by
    have hu : s.filter (Dominant X r c) ⊆ s := filter_subset _ _
    exact cap_side hr ho (fun _ hi => hp _ (hu hi))
      ⟨hy.1.restrict hu,hy.2.1.mono_right hu,fun i hi => hy.2.2 i (hu hi)⟩
      (c := c) (fun _ hi => (mem_filter.mp hi).2)
  linarith only [one true,one false,Copies.side_profit X r s]

end SAP.Quantitative.Rows.Shadow
