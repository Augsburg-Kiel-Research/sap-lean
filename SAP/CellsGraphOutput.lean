/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.CellsGraphReplay

@[expose] public section

/-! Reading the reward of the compiled table. Every profitable output
has an actual path, with a checked set of cell assignments. -/
namespace SAP.Cells.Graph
open Game Planner Trace Finset Fixed.Config

variable {ι σ E : Type} {I : Instance ι} {m k : ℕ}
    (C : Fixed.Config I m k) (G : Graph ι σ E k)
    [Fintype ι] [DecidableEq ι] [DecidableEq σ]

def play :=
  plan C.η (C.U/(Scale.padded C.η C.N)^4) (terminal C) (states C G)
    (stages C G C.T.ids.reverse) (startState C G) ([],[]) 0 (fun _ => 1)

theorem option_selected (r : Row (State C σ)) (M : Fin k × ι → ℚ)
    (a : Move C σ E) (bs : List (Move C σ E)) :
    ∃ b ∈ a :: bs, execute C.η (C.U/(Scale.padded C.η C.N)^4) r M (options a bs) =
      execute C.η (C.U/(Scale.padded C.η C.N)^4) r M (.one b) := by
  induction bs with
  | nil => exact ⟨a,List.mem_cons_self,rfl⟩
  | cons c cs ih =>
    rw [options,execute]
    split
    · exact ⟨c,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
    · obtain ⟨b,hb,hb'⟩ := ih
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨b,List.mem_cons_self,hb'⟩
      · exact ⟨b,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb),hb'⟩

def net (I : Instance ι) (G : Graph ι σ E k) (w : W ι E k) :=
  earned I w.2 - G.lossOf w.1

theorem payment (r : Row (State C σ)) (M : Fin k × ι → ℚ) (i : ι) (s : State C σ)
    (h : W ι E k) :
    let a := execute C.η (C.U/(Scale.padded C.η C.N)^4) r M (stage C G i s)
    net I G (a.update h) = a.reward + net I G h := by
  cases s with
  | none => simp [stage,stop,fixed,execute]
  | some p =>
    obtain ⟨v,q⟩ := p
    dsimp only [stage]
    obtain ⟨b,hb,he⟩ := option_selected C r M (stop C) (actions C G q i v)
    rw [he]
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [stop,fixed,execute]
    obtain ⟨e,_,hb⟩ := List.mem_flatMap.mp hb
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [skip,fixed,execute,net,lossOf]
      ring
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    simp [execute,take,net,lossOf,earned]
    ring

theorem paid (xs : List ι) (r : List (Row (State C σ))) (M : Fin k × ι → ℚ)
    (s : State C σ) (h : W ι E k) (v : ℚ) (hv : v = net I G h) :
    let answer := forward C.η (C.U/(Scale.padded C.η C.N)^4) (terminal C) (stages C G xs) r s h v M
    answer.2 ≤ net I G answer.1 := by
  induction xs generalizing r M s h v with
  | nil =>
    have hu := mul_nonneg (Nat.cast_nonneg (α := ℚ) C.T.ids.length) C.price
    cases s <;> simp [stages,forward,terminal,hv,U,hu]
  | cons i xs ih =>
    simp only [stages,List.map_cons,forward]
    apply ih
    rw [payment,hv,add_comm]

def reaches (target : ℚ) :=
  target ≤ 0 ∨ (ok C G (play C G).1 ∧ target ≤ net I G (play C G).1)

theorem bound (path : ι → E) {x : ι → Fin k → ℚ}
    (A : Fractional I C.width C.η x)
    (allow : ∀ i c, 0 < x i c → C.allowed i c = true ∧ G.allowed (path i) c = true)
    (route : G.routed path C.T.ids.reverse G.start)
    (comp : C.T.ids.reverse.Pairwise (fun i j => ∀ c, 0 < x i c → C.T.last i < G.limit (path j) c))
    (hp : C.P ≤ fractionalValue I x)
    (hi : Fintype.card ι ≤ C.N) (hk : k ≤ C.N) :
    reaches C G (-charge G path C.T.ids.reverse + (1-11*C.η)*fractionalValue I x) := by
  classical
  have hu : 0 ≤ C.U := mul_nonneg (Nat.cast_nonneg _) C.price
  have hb : C.U ≤ C.N * fractionalValue I x := by
    rw [U,C.ids_length]
    exact mul_le_mul (by exact_mod_cast hi) hp C.price (by positivity)
  have he := estimate C.T A C.accuracy C.upper C.padded C.slots hi (by simpa using hk)
    hu hb (states_cover C G) (valid C G) (follows C G path allow route comp)
  change _ ≤ returned (ok C G) 0 (play C G) at he
  unfold returned at he
  split at he
  · rename_i h
    rcases le_max_iff.mp he with he|he
    · exact .inl he
    · exact .inr ⟨h,he.trans (paid C G _ _ _ _ _ _ (by simp [net,earned,lossOf]))⟩
  · exact .inl he


theorem some_guess (path : ι → E) {x : ι → Fin k → ℚ}
    (A : Fractional I C.width C.η x)
    (allow : ∀ i c, 0 < x i c → C.permit i c = true ∧ G.allowed (path i) c = true)
    (route : G.routed path C.T.ids.reverse G.start)
    (comp : C.T.ids.reverse.Pairwise (fun i j => ∀ c, 0 < x i c → C.T.last i < G.limit (path j) c))
    (hi : Fintype.card ι ≤ C.N) (hk : k ≤ C.N) :
    let goal := -charge G path C.T.ids.reverse + (1-11*C.η)*fractionalValue I x
    goal ≤ 0 ∨ ∃ i ∈ C.T.ids, ok (C.guess i) G (play (C.guess i) G).1 ∧
      goal ≤ net I G (play (C.guess i) G).1 := by
  let s := univ.filter fun i => ∃ c, 0 < x i c
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi',hmax⟩ := exists_max_image s I.profit hn
    obtain ⟨c,hc⟩ := (mem_filter.mp hi').2
    have cap (j : ι) (d : Fin k) (h : 0 < x j d) : I.profit j ≤ (C.guess i).P :=
      hmax _ (mem_filter.mpr ⟨mem_univ _,d,h⟩)
    have allowed' (j : ι) (d : Fin k) (h : 0 < x j d) :
        (C.guess i).allowed j d = true ∧ G.allowed (path j) d = true :=
      ⟨by simp only [Fixed.Config.allowed,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨(allow _ _ h).1,cap j d h,A.small j d h⟩, (allow _ _ h).2⟩
    have reach : reaches (C.guess i) G
        (-charge G path C.T.ids.reverse + (1-11*C.η)*fractionalValue I x) := by
      rcases le_total (I.profit i) (fractionalValue I x) with h|h
      · exact bound (C.guess i) G path A allowed' route comp h hi hk
      have hpos : 0 ≤ 1-11*C.η := by linarith [C.upper]
      have hsub (j : ι) (d : Fin k) (h : 0 < singletonWeight i c j d) : 0 < x j d := by
        by_cases he : j = i ∧ d = c
        · obtain ⟨rfl,rfl⟩ := he
          exact hc
        · simp [singletonWeight,he] at h
      have ht := bound (C.guess i) G path (A.single C.upper hc)
        (fun j d h => allowed' j d (hsub j d h)) route
        (comp.imp fun {a b} t d h => t d (hsub a d h)) (single_profit I i c).symm.le hi hk
      rw [single_profit] at ht
      have hl := add_le_add_right (mul_le_mul_of_nonneg_left h hpos)
        (-charge G path C.T.ids.reverse)
      exact ht.imp (hl.trans ·) (fun e => ⟨e.1,hl.trans e.2⟩)
    exact reach.imp id (fun e => ⟨i,C.T.all i,e⟩)
  · have hx (i : ι) (c : Fin k) : x i c = 0 := by
      exact le_antisymm (le_of_not_gt fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ _,c,h⟩⟩)
        (A.nonneg i c)
    exact .inl (by simp [fractionalValue,hx,charge_nonneg])

end SAP.Cells.Graph
