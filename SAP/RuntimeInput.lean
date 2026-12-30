/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.RuntimeFold
public import SAP.Large

@[expose] public section

/-! # The binary input and output convention for uniform storage allocation

The order of the rational quadruples gives the identifiers. No injection
or additional tags, and no numerical upper bounds, have to be supplied.
A stored function on labels is a vector in the same order. -/
namespace SAP.Runtime

abbrev Row := ℚ × ℚ × ℚ × ℚ
abbrev Input := ℚ × List Row
abbrev Job := Row × ℕ
abbrev Output := List (Bool × ℚ)

/-- An abstract description of an input. Only `Source.data` is read by a machine. -/
structure Source where
  Label : Type
  [dec : DecidableEq Label]
  [fin : Fintype Label]
  X : Instance Label
  ids : List Label
  nodup : ids.Nodup
  all : ∀ i, i ∈ ids

attribute [instance] Source.dec Source.fin

namespace Source

variable (D : Source)

def row (i : D.Label) := (D.X.start i,D.X.stop i,D.X.height i,D.X.profit i)
def data : Input := (D.X.capacity,D.ids.map D.row)

def index : D.Label ↪ ℕ :=
  ⟨D.ids.idxOf,fun {i _} => (List.idxOf_inj (D.all i)).mp⟩

theorem index_lt (i : D.Label) : D.index i < D.ids.length :=
  List.idxOf_lt_length_iff.mpr (D.all i)

theorem card : Fintype.card D.Label = D.ids.length := by
  have he : D.ids.toFinset = Finset.univ := by ext; simp [D.all]
  rw [← Finset.card_univ,← he,List.toFinset_card_of_nodup D.nodup]

def tag : D.Label ↪ Fin (Fintype.card D.Label) :=
  ⟨fun i => ⟨D.index i,D.card.symm ▸ D.index_lt i⟩,
    fun {_ _} h => D.index.injective (congrArg Fin.val h)⟩

def job (i : D.Label) : Job := (D.row i,D.index i)

theorem job_inj : Function.Injective D.job :=
  fun _ _ h => D.index.injective (congrArg Prod.snd h)

theorem jobs : D.data.2.zipIdx = D.ids.map D.job := by
  apply List.ext_getElem (by simp [data])
  intro i hl hr
  have hi : i < D.ids.length := by simpa using hr
  simp [data,job,List.getElem_zipIdx]
  exact (D.nodup.idxOf_getElem i hi).symm

def tab {A : Type} (f : D.Label → A) := D.ids.map f

theorem tab_index {A : Type} (f : D.Label → A) (i : D.Label) :
    (D.tab f)[D.index i]? = some (f i) := by
  have hi := D.index_lt i
  rw [tab,List.getElem?_map,List.getElem?_eq_getElem hi]
  change some (f D.ids[D.ids.idxOf i]) = _
  exact congrArg (fun j => some (f j)) (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (D.all i)))

def answer (s : Answer D.Label) : Output :=
  D.tab fun i => (decide (i ∈ s.tasks),s.addr i)

theorem answer_index (s : Answer D.Label) (i : D.Label) :
    (D.answer s)[D.index i]? = some (decide (i ∈ s.tasks),s.addr i) :=
  D.tab_index _ _

end Source

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R} {D : Ω → Source}

abbrev HasInput (e : Ω → R) (D : Ω → Source) := Runs e (fun x => (D x).data)

abbrev HasJob (e : Ω → R) (D : Ω → Source) (i : ∀ x, (D x).Label) :=
  Runs e (fun x => (D x).job (i x))

abbrev HasJobs (e : Ω → R) (D : Ω → Source) (l : ∀ x, List (D x).Label) :=
  Scan e l (fun x => (D x).job)

abbrev HasTab (e : Ω → R) (D : Ω → Source) (f : ∀ x, (D x).Label → A) :=
  Runs e (fun x => (D x).tab (f x))

theorem HasInput.capacity (h : HasInput e D) :
    Runs e (fun x => (D x).X.capacity) := h.fst

theorem HasInput.ids (h : HasInput e D) : HasJobs e D (fun x => (D x).ids) :=
  h.snd.zipIdx.congr fun x => (D x).jobs

theorem HasInput.num (h : HasInput e D) :
    Runs e (fun x => (D x).ids.length) := Scan.count h.ids

theorem HasInput.card (h : HasInput e D) :
    Runs e (fun x => Fintype.card (D x).Label) :=
  h.num.congr fun x => (D x).card.symm

theorem HasInput.tab (h : HasInput e D) (f : ∀ x, (D x).Label → A)
    (k : Runs (read (fun x => (D x).ids) e (fun x => (D x).job))
      (fun u => f u.w u.item)) : HasTab e D f :=
  Scan.map h.ids f k

variable {i j : ∀ x, (D x).Label}

theorem HasJob.start (h : HasJob e D i) :
    Runs e (fun x => (D x).X.start (i x)) := h.fst.fst

theorem HasJob.stop (h : HasJob e D i) :
    Runs e (fun x => (D x).X.stop (i x)) := h.fst.snd.fst

theorem HasJob.height (h : HasJob e D i) :
    Runs e (fun x => (D x).X.height (i x)) := h.fst.snd.snd.fst

theorem HasJob.profit (h : HasJob e D i) :
    Runs e (fun x => (D x).X.profit (i x)) := h.fst.snd.snd.snd

theorem HasJob.index (h : HasJob e D i) :
    Runs e (fun x => (D x).index (i x)) := h.snd

theorem HasJob.eq (h : HasJob e D i) (k : HasJob e D j) :
    Runs e (fun x => decide (i x = j x)) :=
  (h.index.equal k.index).congr fun x => by simp

theorem HasJob.meet (h : HasJob e D i) (k : HasJob e D j) :
    Runs e (fun x => decide ((D x).X.Meet (i x) (j x))) :=
  (h.start.lt k.stop).conj (k.start.lt h.stop)

theorem HasJob.active (h : HasJob e D i) {t : Ω → ℚ} (ht : Runs e t) :
    Runs e (fun x => decide ((D x).X.Active (i x) (t x))) :=
  (h.start.le ht).conj (ht.lt h.stop)

theorem HasTab.apply [Inhabited A] {f : ∀ x, (D x).Label → A}
    (h : HasTab e D f) (k : HasJob e D i) :
    Runs e (fun x => f x (i x)) :=
  ((h.atIndex k.index).getD (.const default)).congr fun x => by rw [Source.tab_index]; rfl

theorem HasJobs.arrivals {l : ∀ x, List (D x).Label} (h : HasJobs e D l) :
    HasJobs e D (fun x => (D x).X.arrivals (l x)) :=
  Scan.sort h (fun x => (D x).X.start) (Runs.item _ _ _).fst.fst

end SAP.Runtime
