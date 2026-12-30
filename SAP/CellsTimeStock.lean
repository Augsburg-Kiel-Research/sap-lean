/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadTable

@[expose] public section

/-! Every table location is represented, even for an interval whose endpoints are
reversed. Bounding the records requires only the path and stored coordinates,
so the induction below does not require the interval hypothesis of `Trial.safe`. -/
namespace SAP.Quantitative.Trim.Broad.Trial

variable {ι σ W : Type} {T : Trial ι σ W} {G : Grid} {P R S : Pool ι σ W}
    {l u r : ℚ} {Q : Cell}

private def OnGrid (G : Grid) (B : Stock ι) :=
  ∀ i, (B.L i = 0 ∨ B.L i ∈ G.points) ∧ (B.R i = 0 ∨ B.R i ∈ G.points)

private theorem OnGrid.join [LinearOrder ι] {A B : Stock ι}
    (ha : OnGrid G A) (hb : OnGrid G B) : OnGrid G (A.join B) := by
  intro i
  simp only [Stock.join]
  split
  · exact ha i
  · exact hb i

variable [Fintype ι]

private def Recorded (T : Trial ι σ W) (G : Grid) (l r : ℚ) (P : Pool ι σ W) :=
  ∀ a b e, ((a,b),e) ∈ P →
    a ∈ T.D.states ∧ b ∈ T.D.states ∧ T.D.Path l r a b e.x ∧
    e.k ≤ budget ι ∧ OnGrid G e.S

private theorem recorded_blank : Recorded T G l r (T.blank l r) := by
  intro a b e he
  obtain ⟨ha,hb,h⟩ := mem_tab.mp he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨ha,hb,T.D.valid hx,Nat.zero_le _,fun _ => ⟨.inl rfl,.inl rfl⟩⟩

variable [DecidableEq σ]

private theorem recorded_compact {ps : List (Pool ι σ W)}
    (h : ∀ B ∈ ps, Recorded T G l r B) : Recorded T G l r (T.compact ps) := by
  intro a b e he
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp (mem_tab.mp he).2.2
  have hh := (List.mem_filter.mp (List.argmax_mem (Option.mem_toList.mp hk))).1
  obtain ⟨B,hB,hb⟩ := List.mem_flatten.mp (mem_get.mp hh)
  exact h B hB a b e hb

variable [LinearOrder ι]

private theorem Recorded.merge (hp : Recorded T G l u P) (hr : Recorded T G u r R) :
    Recorded T G l r (T.merge P R) := by
  intro a c p h
  obtain ⟨ha,hc,hh⟩ := mem_tab.mp h
  simp only [List.mem_flatMap,List.mem_map,mem_get] at hh
  obtain ⟨b,_,e,he,f,hf,rfl⟩ := hh
  obtain ⟨_,_,pe,_,se⟩ := hp _ _ _ he
  obtain ⟨_,_,pf,_,sf⟩ := hr _ _ _ hf
  exact ⟨ha,hc,T.D.glue pe pf,min_le_left _ _,se.join sf⟩

private theorem Recorded.frame (hq : Q ∈ G.cells) (hp : Recorded T G Q.l Q.s P)
    (hr : Recorded T G Q.s Q.t R) (hs : Recorded T G Q.t Q.r S) :
    Recorded T G Q.l Q.r (T.frame Q P R S) := by
  intro a d p h
  obtain ⟨ha,hd,hh⟩ := mem_tab.mp h
  simp only [List.mem_flatMap,List.mem_map,mem_get] at hh
  obtain ⟨b,_,c,_,e,he,f,hf,g,hg,rfl⟩ := hh
  obtain ⟨_,_,pe,_,se⟩ := hp _ _ _ he
  obtain ⟨_,_,pf,_,sf⟩ := hr _ _ _ hf
  obtain ⟨_,_,pg,_,sg⟩ := hs _ _ _ hg
  have hm : OnGrid G (T.localJobs Q a b c d) :=
    fun _ => ⟨.inr (G.mem hq).2.1,.inr (G.mem hq).2.2.1⟩
  exact ⟨ha,hd,T.D.glue pe (T.D.glue pf pg),min_le_left _ _,(se.join (sf.join sg)).join hm⟩

private theorem recorded {d : ℕ} (hl : l ∈ G.points) (hr : r ∈ G.points) :
    Recorded T G l r (T.compute G d (l,r)) := by
  induction d generalizing l r with
  | zero =>
    rw [init hl hr]
    exact recorded_blank
  | succ d ih =>
    rw [succ hl hr]
    apply recorded_compact
    intro B hB
    rcases List.mem_cons.mp hB with rfl|hB
    · exact recorded_blank
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hB
    have hm := (List.mem_filter.mp hQ).1
    obtain ⟨h₀,h₁,h₂,h₃⟩ := G.mem hm
    exact (ih hl h₀).merge
      ((Recorded.frame hm (ih h₀ h₁) (ih h₁ h₂) (ih h₂ h₃)).merge (ih h₃ hr))

theorem stored {T : Trial ι σ W} {G : Grid} {d : ℕ} {l r : ℚ}
    (hl : l ∈ G.points) (hr : r ∈ G.points) {a b : σ} {e : Entry ι W}
    (he : ((a,b),e) ∈ T.compute G d (l,r)) :
    a ∈ T.D.states ∧ b ∈ T.D.states ∧ T.D.Path l r a b e.x ∧ e.k ≤ budget ι ∧
      ∀ i, (e.S.L i = 0 ∨ e.S.L i ∈ G.points) ∧ (e.S.R i = 0 ∨ e.S.R i ∈ G.points) :=
  recorded (T := T) (d := d) hl hr _ _ _ he

end SAP.Quantitative.Trim.Broad.Trial
