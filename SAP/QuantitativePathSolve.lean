/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativePathEmbedding

@[expose] public section

/-!
# Exact algorithm for the path and its bottleneck placements

One choice per edge and possible witnessing task suffices. Dummy
choices pay the edge reward without taking a task. The completeness
statement quantifies over every route and every feasible packing
whose depths equal their lifetime minima on that route.
-/
namespace SAP.Quantitative.Path.Board
open Finset Cells
attribute [local instance] choiceOrder
attribute [local irreducible] Path.select

variable {ι E σ : Type} [LinearOrder ι] [LinearOrder E] [Fintype ι]
    {X : Instance ι} {m : ℕ} {T : Schedule X m}
    {B : Board T E σ} {p : Finset E} {s : Finset ι} {d : ι → ℚ}

theorem Witnessed.embed (h : B.Witnessed p s d) (hp : B.Route p) :
    ∃ u ⊆ B.pool, Full B.arc m u ∧ u.sum B.pay = p.sum B.reward + X.value s := by
  obtain ⟨a,ha⟩ := h.assign
  let u := p.image (pick a)
  have hs : u ⊆ B.pool := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact ha.mem h hp he
  have hf : Full B.arc m u := by
    constructor
    · intro x hx y hy ne
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
      have hn : e ≠ f := fun eq => ne (by rw [eq])
      rcases le_total (B.arc (pick a e)).top (B.arc (pick a f)).top with ht | ht
      · exact Or.inl (ha.side h hp he hf hn ht)
      · exact Or.inr (ha.side h hp hf he hn.symm ht)
    · unfold u; rw [image_image]; exact hp.full
  have hl : labels u = s := by
    ext i
    rw [mem_labels]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨e,hm,rfl⟩ := mem_image.mp hx
      exact (ha.task e hm i he).1
    · intro hi
      obtain ⟨e,he,h'⟩ := ha.all _ hi
      exact ⟨_,mem_image_of_mem (pick a) he,h'⟩
  have he : u.image step = p := by
    unfold u
    rw [image_image]
    exact image_id
  exact ⟨u,hs,hf,by rw [pay_eq hs hf.1,he,hl]⟩

variable [DecidableEq σ]

def run (B : Board T E σ) := Path.select B.arc B.pay B.pool

def routeOf (B : Board T E σ) := B.run.image step

def result (B : Board T E σ) := B.output B.run

theorem solve (hp : B.Route p) (h : B.Witnessed p s d) :
    B.Route B.routeOf ∧ B.Witnessed B.routeOf B.result.tasks (B.depth B.run) ∧
    X.Valid B.result ∧
    p.sum B.reward + X.value s ≤ B.routeOf.sum B.reward + X.value B.result.tasks := by
  obtain ⟨u,hu,hf,he⟩ := h.embed hp
  have ht (x : Choice E ι) (hx : x ∈ B.pool) : (B.arc x).time < m :=
    B.time _ (mem_pool.mp hx).1
  obtain ⟨hs,hg,hb⟩ := select_spec B.pay ht hu hf
  have hr := route hs hg
  have ha := read hs hg.1
  exact ⟨hr,ha,ha.valid hr,he.symm.trans_le (hb.trans_eq (pay_eq hs hg.1))⟩

theorem safe (hp : B.Route p) :
    B.Route B.routeOf ∧ B.Witnessed B.routeOf B.result.tasks (B.depth B.run) ∧ X.Valid B.result := by
  have he : B.Witnessed p ∅ (fun _ => 0) := by constructor <;> simp
  obtain ⟨hr,hw,hv,_⟩ := solve hp he
  exact ⟨hr,hw,hv⟩

theorem table_size (B : Board T E σ) :
    ((Arc.separator B.arc).regions B.pool).length ≤
      (B.edges.card * (Fintype.card ι + 1)+1)^2 := by
  rw [((Arc.separator B.arc).sizes B.pool B.pool).1]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right B.pool_size _) _

end SAP.Quantitative.Path.Board
