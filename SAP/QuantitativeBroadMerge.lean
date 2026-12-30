/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeBroadPool

@[expose] public section

/-!
# Concatenation preserving path revenue

Only the endpoint states of each interval must agree with the
reference. Inside an interval the table is free to change the path.
-/
namespace SAP.Quantitative.Trim.Broad.Trial
variable {ι σ W : Type} (T : Trial ι σ W)

structure Trace (read : ℚ → σ) (l r : ℚ) (a b : σ) (x : W) : Prop where
  path : T.D.Path l r a b x
  short : T.D.short x
  see : ∀ z, l ≤ z → z ≤ r → read z = T.D.atHeight a b x z

variable {T} {l u r : ℚ} {a b c : σ} {x : W} {read : ℚ → σ}

theorem Trace.split (h : T.Trace read l r a c x) (hl : l ≤ u) (hr : u ≤ r) :
    ∃ b y z, x = T.D.join y z ∧ T.Trace read l u a b y ∧ T.Trace read u r b c z := by
  obtain ⟨b,y,z,eq,hy,hz,sy,sz⟩ := T.D.split h.path h.short hl hr
  refine ⟨b,y,z,eq,⟨hy,sy,?_⟩,⟨hz,sz,?_⟩⟩
  · intro t h₁ h₂
    rw [h.see t h₁ (h₂.trans hr),eq,T.D.left hy hz h₂]
  · intro t h₁ h₂
    rw [h.see t (hl.trans h₁) h₂,eq,T.D.right hy hz h₁]

theorem Trace.ends (h : T.Trace read l r a b x) (hl : l ≤ r) :
    read l = a ∧ read r = b :=
  ⟨(h.see l le_rfl hl).trans (T.D.first h.path).2,
    (h.see r hl le_rfl).trans (T.D.last h.path).2⟩

variable [LinearOrder ι] [Fintype ι] [DecidableEq σ]

def merge (T : Trial ι σ W) (P R : Pool ι σ W) :=
  T.tab fun a c => T.D.states.flatMap fun b =>
    (get P a b).flatMap fun e => (get R b c).map (fun f => T.join e f)

def frame (T : Trial ι σ W) (Q : Cell) (P R S : Pool ι σ W) :=
  T.tab fun a d => T.D.states.flatMap fun b => T.D.states.flatMap fun c =>
    (get P a b).flatMap fun e => (get R b c).flatMap fun f =>
      (get S c d).map (fun g => T.combine Q a b c d e f g)

variable {P R S : Pool ι σ W} {Q : Cell} {i j k w : ℕ}

theorem Safe.merge (hP : T.Safe l u P) (hR : T.Safe u r R)
    (hl : l ≤ u) (hr : u ≤ r) : T.Safe l r (T.merge P R) := by
  intro a c p hp
  have hh := (mem_tab.mp hp).2.2
  simp only [List.mem_flatMap,List.mem_map,mem_get] at hh
  obtain ⟨b,_,e,he,f,hf,rfl⟩ := hh
  exact (hP _ _ _ he).join (hR _ _ _ hf) hl hr

theorem Safe.frame (hP : T.Safe Q.l Q.s P) (hR : T.Safe Q.s Q.t R)
    (hS : T.Safe Q.t Q.r S) : T.Safe Q.l Q.r (T.frame Q P R S) := by
  intro a d p hp
  have hh := (mem_tab.mp hp).2.2
  simp only [List.mem_flatMap,List.mem_map,mem_get] at hh
  obtain ⟨b,_,c,_,e,he,f,hf,g,hg,rfl⟩ := hh
  exact (hP _ _ _ he).combine (hR _ _ _ hf) (hS _ _ _ hg)

theorem Gain.merge (hP : T.Gain l u P read i) (hR : T.Gain u r R read j)
    (hl : l ≤ u) (hr : u ≤ r) :
    T.Gain l r (T.merge P R) read (min (budget ι) (i+j)) := by
  intro a c x hx hs hz
  have h : T.Trace read l r a c x := ⟨hx,hs,hz⟩
  obtain ⟨b,y,z,eq,hy,hw⟩ := h.split hl hr
  obtain ⟨e,he,hi,he'⟩ := hP _ _ _ hy.path hy.short hy.see
  obtain ⟨f,hf,hj,hf'⟩ := hR _ _ _ hw.path hw.short hw.see
  refine ⟨T.join e f,mem_tab.mpr ⟨(T.D.first hx).1,(T.D.last hx).1,?_⟩,
    min_le_min le_rfl (Nat.add_le_add hi hj),?_⟩
  · simp only [List.mem_flatMap,List.mem_map,mem_get]
    exact ⟨b,(T.D.first hw.path).1,e,he,f,hf,rfl⟩
  · simp only [eq,join,T.D.add]
    exact add_le_add he' hf'

theorem Gain.frame (hP : T.Gain Q.l Q.s P read i) (hR : T.Gain Q.s Q.t R read j)
    (hS : T.Gain Q.t Q.r S read k)
    (hl : w ≤ (T.localJobs Q (read Q.l) (read Q.s) (read Q.t) (read Q.r)).jobs.sum
      (coupon T.X T.j))
    (hc : (j+w : ℕ)*T.unit ≤ Q.t-Q.s) :
    T.Gain Q.l Q.r (T.frame Q P R S) read (min (budget ι) (i+(j+w)+k)) := by
  intro a d x hx hs hz
  have h : T.Trace read Q.l Q.r a d x := ⟨hx,hs,hz⟩
  obtain ⟨b,y,z,eq,hy,hw⟩ := h.split Q.ls.le (Q.st.trans Q.tr).le
  obtain ⟨c,u,v,eq',hu,hv⟩ := hw.split Q.st.le Q.tr.le
  obtain ⟨e,he,hi,he'⟩ := hP _ _ _ hy.path hy.short hy.see
  obtain ⟨f,hf,hj,hf'⟩ := hR _ _ _ hu.path hu.short hu.see
  obtain ⟨g,hg,hk,hg'⟩ := hS _ _ _ hv.path hv.short hv.see
  refine ⟨T.combine Q a b c d e f g,mem_tab.mpr ⟨(T.D.first hx).1,(T.D.last hx).1,?_⟩,
    min_le_min le_rfl (Nat.add_le_add (Nat.add_le_add hi ?_) hk),?_⟩
  · simp only [List.mem_flatMap,List.mem_map,mem_get]
    exact ⟨b,(T.D.first hu.path).1,c,(T.D.first hv.path).1,e,he,f,hf,g,hg,rfl⟩
  · rw [(hy.ends Q.ls.le).1,(hy.ends Q.ls.le).2,(hv.ends Q.tr.le).1,(hv.ends Q.tr.le).2] at hl
    exact le_min (Nat.le_floor ((le_div_iff₀ (mesh_pos T.X T.j)).mpr hc))
      (Nat.add_le_add hj hl)
  · simp only [eq,eq',combine,T.D.add]
    exact add_le_add he' (add_le_add hf' hg')

end SAP.Quantitative.Trim.Broad.Trial
