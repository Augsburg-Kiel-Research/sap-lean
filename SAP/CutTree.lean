/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CutMenu

@[expose] public section

/-! A geometric tree certifies membership in the finite program without
supplying boundary lists or recipes for the dynamic program. In each disk
take exactly the surviving candidates that are not inside any child. -/
namespace SAP.Dissection.Menu
open Finset
variable {α : Type} [DecidableEq α] (M : Menu α) (ok : α → α → Prop) [DecidableRel ok]
    (s : Finset α)

def pending (p : Disk α) (ps : Finset (Disk α)) :=
  (s ∩ p.inside) \ ps.biUnion Disk.inside

inductive Tree : Disk α → Prop where
  | node (p : Disk α) (ps : Finset (Disk α))
    (disk : p ∈ M.disks)
    (degree : ps.card ≤ M.degree)
    (width : (s ∩ p.boundary).card ≤ M.cap)
    (count : (pending s p ps).card ≤ M.cap)
    (inside : ∀ b ∈ ps, b.inside ⊆ p.inside)
    (separates : ∀ b ∈ ps, Separates ok b s)
    (apart : ∀ b ∈ ps, ∀ c ∈ ps, b ≠ c → Cross ok b.inside c.inside)
    (below : ∀ b ∈ ps, Tree b) : Tree p

variable {M ok s} {p : Disk α}

omit [DecidableRel ok] in
theorem Tree.disk (t : M.Tree ok s p) : p ∈ M.disks := by cases t; assumption

omit [DecidableRel ok] in
theorem Tree.width (t : M.Tree ok s p) : (s ∩ p.boundary).card ≤ M.cap := by
  cases t; assumption

theorem Tree.derive (t : M.Tree ok s p) (legal : Legal ok s)
    (ids : ∀ i ∈ s, i ∈ M.ids) (root : Region α) (L : Finset α)
    (hl : L ⊆ s ∩ p.boundary) :
    Derives (compile ok (root :: M.states ok) (M.proposals ok))
      (index ok p L) (s ∩ p.inside) := by
  induction t generalizing L with
  | node p ps disk degree width count inside separates apart below ih =>
    let G := pending s p ps
    have hg : G ⊆ s ∩ p.inside := sdiff_subset
    have sg : G ⊆ s := hg.trans inter_subset_left
    have sl : L ⊆ s := hl.trans inter_subset_left
    have lm : L ∈ M.lists :=
      subsets_complete (fun i hi => ids i (sl hi)) ((card_le_card hl).trans width)
    have gm : G ∈ M.lists := subsets_complete (fun i hi => ids i (sg hi)) count
    have pm : ps ∈ M.parts := subsets_complete (fun b hb => (below b hb).disk) degree
    have newLists (b : Disk α) : (L ∪ G) ∩ b.boundary ⊆ s ∩ b.boundary :=
      inter_subset_inter_right (union_subset sl sg)
    have okset : s ∩ p.inside ⊆ index ok p L := by
      intro i hi
      obtain ⟨hs,hp⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨hp,fun j hj => legal j (sl hj) i hs
        (by rintro rfl; exact disjoint_left.mp p.disjoint hp (mem_inter.mp (hl hj)).2)⟩
    have hs : Split ok p L G ps := by
      refine ⟨hl.trans inter_subset_right,hg.trans okset,
        fun i hi j hj => legal i (sg hi) j (sg hj),inside,?_,
        fun b hb i hi j hj => separates b hb i hi j (union_subset sl sg hj),apart⟩
      intro b hb
      exact disjoint_left.mpr fun i hi hg' =>
        (mem_sdiff.mp hg').2 (mem_biUnion.mpr ⟨b,hb,hi⟩)
    apply hs.derive okset (fun i hi j hj =>
      legal i (mem_inter.mp hi).1 j (mem_inter.mp hj).1) hg
    · intro i hi hn
      exact mem_biUnion.mp (by_contra fun nn => hn (mem_sdiff.mpr ⟨hi,nn⟩))
    · refine mem_compile.mpr ⟨proposal disk lm gm pm,hs.sound,?_⟩
      intro A hA
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hA
      apply List.mem_cons_of_mem
      apply state (below b hb).disk
      exact subsets_complete (fun i hi => ids i (mem_inter.mp (newLists b hi)).1)
        ((card_le_card (newLists b)).trans (below b hb).width)
    · intro b hb
      have eq : (s ∩ p.inside) ∩ child ok b L G = s ∩ b.inside := by
        ext i
        constructor
        · intro hi
          exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,
            (mem_filter.mp (mem_inter.mp hi).2).1⟩
        · intro hi
          obtain ⟨hi,hb'⟩ := mem_inter.mp hi
          have hp := mem_inter.mpr ⟨hi,inside b hb hb'⟩
          exact mem_inter.mpr ⟨hp,child_mem okset (fun i hi j hj =>
            legal i (mem_inter.mp hi).1 j (mem_inter.mp hj).1) hg (hs.cut b hb) hp hb'⟩
      rw [eq]
      exact ih b hb _ (newLists b)

end SAP.Dissection.Menu
