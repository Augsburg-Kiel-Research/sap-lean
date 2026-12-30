/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeSegmentOutput

@[expose] public section

/-!
# Attainment of dyadic levels by the comparison path

The sweep of the explicit rows with maximum live demands witnesses
every required bucket. The table therefore earns all row profit plus
one part in 3216 of the small comparison bodies.
-/
namespace SAP.Quantitative.Path.Sweep
open Finset Cells Rows
variable {ι : Type} [LinearOrder ι] [Fintype ι] {X : Instance ι} {m : ℕ}
    {T : Schedule X m} {ok : ι → Bool} {items : Finset (Item ι)} {levels : Finset ℚ}
    {xs : List (Node T ok items levels)} {r a : Answer ι} {s : Finset ι}

theorem projection_exists {p : Finset (Edge ι)} (h : (board T ok items levels).Route p) :
    ∃ ys, (layers T ok items levels).Chain none none ys ∧ project ys = p := by
  let P (e : Node T ok items levels) := e.val ∈ p
  have hf (t : ℕ) (ht : t < m) : ∃ e, P e ∧ ((layers T ok items levels).time e).val = t := by
    obtain ⟨e,he,ht⟩ := layer h ht
    exact ⟨⟨e,h.sub he⟩,he,ht⟩
  obtain ⟨ys,hy,hp⟩ := Layers.chain_exists _ P hf
    (fun e f he hf ht => h.next e he f hf ht)
  refine ⟨ys,hy,Subset.antisymm ?_ ?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := (mem_project _).mp he
    exact hp f hf
  · intro e he
    obtain ⟨f,hf,ht⟩ := hy.filled (t := time e) (Nat.zero_le _) ((checked h he).1)
    exact (mem_project _).mpr ⟨f,hf,h.inj (hp f hf) he ht⟩

theorem attained_tag (h : Load X r s) {i : ι} (hi : i ∈ s)
    (hy : project xs = walk T a (announce T r s)) :
    (layers T ok items levels).MinAt xs i (Bands.bucket X r i) := by
  constructor
  · obtain ⟨t,ht,hm,he⟩ := reaches T h hi
    have hg : encode T a (announce T r s) t ∈ project xs := by
      rw [hy]; exact mem_image_of_mem _ (mem_range.mpr ht)
    obtain ⟨e,hx,eq⟩ := (mem_project _).mp hg
    refine ⟨e,hx,?_,?_⟩
    · change Here T i (time e.val)
      rw [eq]; exact hm
    · change tag X (level e.val) = _
      rw [eq]
      change tag X (announce T r s t) = _
      rw [he,tag,ite_eq_left (h.pos hi)]
      rfl
  · intro e hx hm
    have hg := (mem_project (xs := xs) e.val).mpr ⟨e,hx,rfl⟩
    rw [hy] at hg
    obtain ⟨t,_,he⟩ := mem_image.mp hg
    change Here T i (time e.val) at hm
    rw [← he] at hm
    have ha := announce_at (r := r) (t := t) hi hm
    change _ ≤ tag X (level e.val)
    rw [← he]
    change _ ≤ tag X (announce T r s t)
    rw [tag,ite_eq_left ((h.pos hi).trans_le ha)]
    exact level_le (h.pos hi) ha

theorem compare (ha : ExplicitRows T ok items a) (h : Load X r s)
    (ho : Bands.Offered X r a s) (hp : ∀ i ∈ s, ok i)
    (hz : 0 ∈ levels) (hw : ∀ i ∈ s, width X r i ∈ levels)
    (hh : ∀ i ∈ s, 4*X.height i ≤ width X r i)
    {ρ : ℚ} (hr : Layers.Rate X r s ρ) :
    let D := layers T ok items levels
    ∃ x ∈ D.solve D.tags, X.value a.tasks + ρ * X.value s ≤ D.value x := by
  let D := layers T ok items levels
  have hs := ha.plan ho hz hw
  obtain ⟨ys,hy,hp'⟩ := projection_exists hs.route
  have he : D.weight ys = X.value a.tasks := by
    rw [← projected_weight hy,hp',hs.value]
  dsimp only
  rw [← he]
  exact (D.solved (layers_floor _ _ _ _)).2 ys r s
    ⟨hy,fun e _ => (Layers.mem_tags _).mpr ⟨e,rfl⟩,h,hh,fun i hi =>
      ⟨hp i hi,⟨Nat.zero_le _,T.ends i⟩,attained_tag h hi hp'⟩⟩ ρ hr

end SAP.Quantitative.Path.Sweep
