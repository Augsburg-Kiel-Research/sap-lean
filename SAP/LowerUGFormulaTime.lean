/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerUGParse

@[expose] public section

/-! # The binary formula encoding is polynomial and NP-hard -/

namespace SAP.Lower.Tape.UG
open OAI.UniqueGamesTheorem Cslib.Logic.PL Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

def litCode := encProd encNat encBool
def tripleCode := encProd litCode (encProd litCode litCode)

theorem convert_time : ComputableInPolyTime convert (encList litCode) (encList tripleCode) := by
  have hn := length_list litCode
  have hc := listGetDWithInput (id' (encIn := encList litCode)) (const 0) (0,false)
  have he (n : ℕ) : ComputableInPolyTime (fun x : Clause ℕ => x.getD n (x.getD 0 (0,false)))
      (encList litCode) litCode := by
    have hu := listGetDWithInput (id' (encIn := encList litCode)) (const n) (0,false)
    have h := ite_decide (unary_le' hn (const n)) hc hu
    suffices he : (fun x : Clause ℕ => x.getD n (x.getD 0 (0,false))) =
        (fun x => if x.length ≤ n then x.getD 0 (0,false) else x.getD n (0,false)) by
      rw [he];exact h
    apply funext
    intro x
    by_cases hx : x.length ≤ n
    · simp [hx,List.getD]
    · have hnx : n < x.length := by omega
      simp [hx,List.getD,List.getElem?_eq_getElem hnx]
  have ht := hc.prod ((he 1).prod (he 2))
  exact ite_decide (condition := fun x => 1 ≤ x.length ∧ x.length ≤ 3) (by fun_prop)
    ((cons tripleCode).comp (ht.prod (const []))) (const [constant true,constant false])

theorem emitLit_time : ComputableInPolyTime emitLit litCode (encList encBool) := by
  have hf : ComputableInPolyTime (fun p : ℕ × List Bool =>
      Cslib.Encoding.delimit p.1.bits ++ p.2) (encProd encNat encBits) encBits :=
    of_eq (fun _ => rfl)
  have hd : ComputableInPolyTime (fun n : ℕ => Cslib.Encoding.delimit n.bits) encNat (encList encBool) := by
    simpa only [Function.comp_def,List.append_nil] using!
      ((trans_encList_polyTime encBits encBool).1.comp (hf.comp (id'.prod (const []))))

  exact (cons encBool).comp ((snd _ _).prod (hd.comp (fst _ _)))

theorem emitRow_time : ComputableInPolyTime emitRow tripleCode (encList encBool) := by
  have a := fst litCode (encProd litCode litCode)
  have z := snd litCode (encProd litCode litCode)
  have p := (listAppend encBool).comp ((emitLit_time.comp a).prod (emitLit_time.comp z.fst'))
  have q := (listAppend encBool).comp (p.prod (emitLit_time.comp z.snd'))
  exact (cons encBool).comp ((const true).prod q)

theorem flat_time {α β : Type} {E : α ↪ List Bool} {F : β ↪ List Bool} {f : α → List β}
    (h : ComputableInPolyTime f E (encList F)) :
    ComputableInPolyTime (List.flatMap f) (encList E) (encList F) := by
  have hh := (flatten F).comp (ComputableInPolyTime.map h)
  simpa only [Function.comp_def,←List.flatMap_def] using hh

theorem binary_time : ComputableInPolyTime binary Cslib.Complexity.encCNF encBits := by
  have hc := (flat_time emitRow_time).comp (flat_time convert_time)
  have h := (listAppend encBool).comp (hc.prod (const [false]))
  exact (trans_encList_polyTime encBits encBool).2.comp h

theorem binary_hard :
    NPHard encBits BinaryLanguage.language (fun x => ¬BinaryLanguage.language x) := by
  intro α E A hA
  obtain ⟨r,hr,he⟩ := Cslib.Complexity.ThreeSAT_npHard E A (Cslib.Complexity.mem_NP.mpr hA)
  exact ⟨binary ∘ r,binary_time.comp hr,fun a h => (binary_spec _).mpr ((he a).mp h),
    fun a h hh => h ((he a).mpr ((binary_spec _).mp hh))⟩

end SAP.Lower.Tape.UG
