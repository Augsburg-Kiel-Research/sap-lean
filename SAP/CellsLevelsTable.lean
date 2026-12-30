/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsLevelsReplace

@[expose] public section

/-!
# The level recursion

One call for each time interval and pair of boundary vertices. The
higher table is evaluated once per level, before enumerating the
current entries. The objective retains the explicit path rewards in
full and applies one common loss factor to all fractional claims.
-/
namespace SAP.Cells.Levels

variable {ι σ E : Type} {X : Instance ι} {m : ℕ} {T : Schedule X m}
    (P : Sweep ι σ E m) (L : Level T E) (ls : List (Level T E))
    (as : List (Entry ι σ E)) (η : ℚ) (hη : 0 < η) (h1 : η ≤ 1/32)

def ranges (m : ℕ) := (List.finRange m).tails.flatMap List.inits

theorem mem_ranges (ts : List (Fin m)) : ts ∈ ranges m ↔ ts <:+: List.finRange m := by
  simp only [ranges,List.mem_flatMap,List.mem_tails,List.mem_inits,List.infix_iff_prefix_suffix]
  exact exists_congr fun _ => and_comm

theorem ranges_size (m : ℕ) : (ranges m).length ≤ (m+1)^2 := by
  have hh (zs : List (List (Fin m))) (hz : ∀ z ∈ zs, z.length ≤ m) :
      (zs.flatMap List.inits).length ≤ zs.length * (m+1) := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_inits,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (Nat.succ_le_succ (hz z List.mem_cons_self))
        (ih fun _ h => hz _ (List.mem_cons_of_mem _ h))).trans_eq (Nat.add_comm _ _)
  have he := hh (List.finRange m).tails fun z hz =>
    ((List.mem_tails _ _).mp hz).length_le.trans_eq List.length_finRange
  simpa [ranges,pow_two] using he

def jobs := ranges m ×ˢ (P.vertices ×ˢ P.vertices)

theorem mem_jobs (ts : List (Fin m)) (s t : σ) :
    (ts,s,t) ∈ jobs P ↔ ts <:+: List.finRange m := by
  simp only [jobs,List.mem_product,mem_ranges,P.covered,and_true]

theorem jobs_size : (jobs P).length ≤ (m+1)^2 * P.vertices.length^2 := by
  rw [jobs,List.length_product,List.length_product,pow_two P.vertices.length]
  exact Nat.mul_le_mul_right _ (ranges_size m)

variable [LinearOrder ι] [Fintype ι] [DecidableEq σ] [DecidableEq E]

def call (ts : List (Fin m)) (s t : σ) : Option (Entry ι σ E) :=
  (Chains.solve (L.program P s t) L.keep (rows X as) L.board ts L.good η hη h1).map
    (assemble L as s)

def fill := (jobs P).filterMap fun j => call P L as η hη h1 j.1 j.2.1 j.2.2

def solve : List (Level T E) → List (Entry ι σ E)
  | [] => []
  | l::us =>
    let previous := solve us
    fill P l previous η hη h1

theorem solve_size : (solve P η hη h1 ls).length ≤ (m+1)^2 * P.vertices.length^2 := by
  cases ls with
  | nil => exact Nat.zero_le _
  | cons l us => exact (List.length_filterMap_le _ _).trans (jobs_size P)

theorem fill_spec (ha : Table P ls as η) (hs : Stable P L ls) (hc : Compatible P L ls) :
    Table P (L::ls) (fill P L as η hη h1) η := by
  constructor
  · intro a ha'
    obtain ⟨⟨ts,s,t⟩,hj,h⟩ := List.mem_filterMap.mp ha'
    have ht := (mem_jobs _ _ _ _).mp hj
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    have hv := (Chains.solve_spec (L.program P s t) L.keep (rows X as) L.board ts ht.sublist
      L.good η hη h1).1 _ hb
    exact (assemble_spec P L ls as ha.valid hc ht hv).1
  · intro s es _ hw ht hr p hp
    cases hp with
    | @cons _ _ x hf hm ho hv hp =>
      obtain ⟨zs,js,hd,hz,he,hpay⟩ := replace ha hs s s es hw ht hr hp hv
      let U := L.program P s (P.finish s es)
      have hs := Chains.solve_spec U L.keep (rows X as) L.board (es.map P.time)
        ht.sublist L.good η hη h1
      obtain ⟨hg,hu,hx⟩ := onRange_spec p L _ hf hm
      obtain ⟨b,hb,hh⟩ := hs.2 zs js hz hd _ hg (by
        intro i c hi
        obtain ⟨hpos,hin⟩ := hx _ _ hi
        exact ⟨hin,Level.Equiv.permits P L he i c (ho _ _ hpos hin)⟩)
      obtain ⟨_,hmatch,hvalue⟩ := assemble_spec P L ls as ha.valid hc ht (hs.1 _ hb)
      have hmem : assemble L as s b ∈ fill P L as η hη h1 := by
        refine List.mem_filterMap.mpr ⟨(es.map P.time,s,P.finish s es),
          (mem_jobs _ _ _ _).mpr ht,?_⟩
        exact Option.map_eq_some_iff.mpr ⟨b,hb,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hmem
      refine ⟨j,by rw [hj]; exact hmatch,?_⟩
      rw [hj,hvalue,score,gain_cons]
      change _ ≤ P.pay b.route + _
      change paid (X := X) P as zs js + (1-11*η)*fractionalValue X (onRange T (es.map P.time) x) ≤
        P.pay b.route + Chains.credit (rows X as) b.rows + X.value (assigned b.cell) at hh
      unfold score at hpay
      have hmul := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-11*η by linarith)
      linarith only [hpay,hh,hmul]

theorem solve_spec (h : Coherent P ls) : Table P ls (solve P η hη h1 ls) η := by
  induction h with
  | nil =>
    refine ⟨fun _ h => False.elim (List.not_mem_nil h),?_⟩
    intro s es hn _ _ hr
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨l,hl,_⟩ := hr e List.mem_cons_self
      contradiction
  | cons hs hc _ ih => exact fill_spec _ _ _ _ η hη h1 ih hs hc

end SAP.Cells.Levels
