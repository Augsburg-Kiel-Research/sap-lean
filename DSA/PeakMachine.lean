/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Peak
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace DSA.Machine

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def rowDecoder : Decoder rowCode :=
  Decoder.rat.pair (Decoder.rat.pair Decoder.rat)

def decoder : Decoder dataCode := Decoder.rat.pair rowDecoder.list

/-- Total word function. Invalid strings go through the same bounded decoder. -/
def peakTape (w : Tape) := encRat (peak (decoder.decode w).2)

theorem peakTape_input {n : ℕ} (X : Instance (Fin n)) (ε : ℚ) :
    peakTape (input ε X) = encRat X.peak := by
  rw [peakTape, input, decoder.decode_enc]
  exact congrArg encRat (peak_eq X)

theorem contribution_time : ComputableInPolyTime (fun p : ℚ × Row => contribution p.1 p.2)
    (encProd encRat rowCode) encRat := by
  unfold rowCode contribution
  fun_prop

theorem load_time : ComputableInPolyTime (fun p : List Row × ℚ => loadAt p.1 p.2)
    (encProd (encList rowCode) encRat) encRat :=
  rat_sum.comp (mapWith contribution_time (snd _ _) (fst _ _))

theorem peak_time : ComputableInPolyTime peak (encList rowCode) encRat := by
  have ht : ComputableInPolyTime (fun p : List Row × Row => loadAt p.1 p.2.1)
      (encProd (encList rowCode) rowCode) encRat :=
    load_time.comp ((fst _ _).prod ((fst encRat (encProd encRat encRat)).comp (snd _ _)))
  exact rat_listMaxD.comp ((const 0).prod (mapWith ht id' id'))

theorem peakTape_time : ComputableInPolyTime peakTape encBits encBits := by
  have h := peak_time.comp ((snd encRat (encList rowCode)).comp decoder.computableInPolyTime)
  exact h.of_enc_eq fun _ => rfl

theorem peakTape_tidy : EPTASCost parameter peakTape :=
  of_polyTime _ peakTape_time

end DSA.Machine
