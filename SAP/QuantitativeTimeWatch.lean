/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.QuantitativeTime

@[expose] public section

/-! Every active explicit label is visible on the elementary time interval. -/
namespace SAP.Quantitative.Trim
open Finset Tile Rows Time
variable {ι : Type}

namespace Time

def observes (X : Instance ι) (a : Answer ι) (l r : ℚ) (es : List (Tile ι)) :=
  ∀ t, l ≤ t → t < r → ∀ i ∈ a.tasks, X.Active i t →
    ∃ e ∈ es, e.l ≤ t ∧ t < e.r ∧ i ∈ e.a.tasks ∧ e.a.addr i = a.addr i

variable {X : Instance ι} {a : Answer ι} {l u r z : ℚ} {es fs : List (Tile ι)} {i : ι}

theorem observes.append (h : observes X a l u es) (g : observes X a u r fs) :
    observes X a l r (es ++ fs) := by
  intro t hl hr i hi he
  rcases lt_or_ge t u with ht|ht
  · obtain ⟨e,hm,h'⟩ := h t hl ht _ hi he
    exact ⟨e,List.mem_append.mpr (Or.inl hm),h'⟩
  · obtain ⟨e,hm,h'⟩ := g t ht hr _ hi he
    exact ⟨e,List.mem_append.mpr (Or.inr hm),h'⟩

theorem observes.interval [LinearOrder ι] (ha : Flush X a) (l r : ℚ) :
    observes X a l r [Time.interval X a l r] := by
  intro t hl hr i hi he
  have hm : i ∈ (segment X a l r).tasks :=
    mem_filter.mpr ⟨hi,he.1.trans_lt hr,hl.trans_lt he.2⟩
  exact ⟨_,List.mem_cons_self,hl,hr,hm,segment_addr ha hm⟩

end Time

end SAP.Quantitative.Trim
