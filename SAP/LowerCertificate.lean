/-
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import SAP.LowerGrid

@[expose] public section

/-! # Kernel certificates for the finite arithmetic

The outer sum is split into contiguous ranges. Each equality uses kernel
reduction directly. The block size bounds peak memory during checking.
-/

namespace SAP.Lower.Box

theorem gather (f : ℕ → Box)
    (h0 : segment f 0 32 = 189015193589054015099)
    (h1 : segment f 32 32 = 189736811177832774671)
    (h2 : segment f 64 32 = 190485081951839342705)
    (h3 : segment f 96 32 = 191260866611387088939)
    (h4 : segment f 128 32 = 192065077369344389971)
    (h5 : segment f 160 32 = 192898681363985784413)
    (h6 : segment f 192 32 = 193762704339897660076)
    (h7 : segment f 224 32 = 194658234616010664130)
    (h8 : segment f 256 32 = 195586427360082444813)
    (h9 : segment f 288 32 = 196548509188724484716)
    (h10 : segment f 320 32 = 197545783111144361032)
    (h11 : segment f 352 32 = 198579633832873258159)
    (h12 : segment f 384 32 = 199651533432480263033)
    (h13 : segment f 416 32 = 200763047419115865148)
    (h14 : segment f 448 32 = 201915841170969233503)
    (h15 : segment f 480 32 = 203111686743410883356)
    (h16 : segment f 512 32 = 204352470019431772012)
    (h17 : segment f 544 32 = 205640198152233709577)
    (h18 : segment f 576 32 = 206977007218108300298)
    (h19 : segment f 608 32 = 208365169953857172017)
    (h20 : segment f 640 32 = 209807103392609106648)
    (h21 : segment f 672 32 = 211305376129084177246)
    (h22 : segment f 704 32 = 212862714832142518019)
    (h23 : segment f 736 32 = 214482009467992250688)
    : 19779*scale ≤ 100000 * qLower 768 (segment f 0 768) := by
  rw [segment_add f 0 736 32,Nat.zero_add,h23]
  rw [segment_add f 0 704 32,Nat.zero_add,h22]
  rw [segment_add f 0 672 32,Nat.zero_add,h21]
  rw [segment_add f 0 640 32,Nat.zero_add,h20]
  rw [segment_add f 0 608 32,Nat.zero_add,h19]
  rw [segment_add f 0 576 32,Nat.zero_add,h18]
  rw [segment_add f 0 544 32,Nat.zero_add,h17]
  rw [segment_add f 0 512 32,Nat.zero_add,h16]
  rw [segment_add f 0 480 32,Nat.zero_add,h15]
  rw [segment_add f 0 448 32,Nat.zero_add,h14]
  rw [segment_add f 0 416 32,Nat.zero_add,h13]
  rw [segment_add f 0 384 32,Nat.zero_add,h12]
  rw [segment_add f 0 352 32,Nat.zero_add,h11]
  rw [segment_add f 0 320 32,Nat.zero_add,h10]
  rw [segment_add f 0 288 32,Nat.zero_add,h9]
  rw [segment_add f 0 256 32,Nat.zero_add,h8]
  rw [segment_add f 0 224 32,Nat.zero_add,h7]
  rw [segment_add f 0 192 32,Nat.zero_add,h6]
  rw [segment_add f 0 160 32,Nat.zero_add,h5]
  rw [segment_add f 0 128 32,Nat.zero_add,h4]
  rw [segment_add f 0 96 32,Nat.zero_add,h3]
  rw [segment_add f 0 64 32,Nat.zero_add,h2]
  rw [segment_add f 0 32 32,Nat.zero_add,h1]
  rw [h0]
  decide +kernel

set_option Elab.async false
set_option maxHeartbeats 15000000

private theorem block0 : segment (pieces outer 768) 0 32 = 189015193589054015099 := by decide +kernel
private theorem block1 : segment (pieces outer 768) 32 32 = 189736811177832774671 := by decide +kernel
private theorem block2 : segment (pieces outer 768) 64 32 = 190485081951839342705 := by decide +kernel
private theorem block3 : segment (pieces outer 768) 96 32 = 191260866611387088939 := by decide +kernel
private theorem block4 : segment (pieces outer 768) 128 32 = 192065077369344389971 := by decide +kernel
private theorem block5 : segment (pieces outer 768) 160 32 = 192898681363985784413 := by decide +kernel
private theorem block6 : segment (pieces outer 768) 192 32 = 193762704339897660076 := by decide +kernel
private theorem block7 : segment (pieces outer 768) 224 32 = 194658234616010664130 := by decide +kernel
private theorem block8 : segment (pieces outer 768) 256 32 = 195586427360082444813 := by decide +kernel
private theorem block9 : segment (pieces outer 768) 288 32 = 196548509188724484716 := by decide +kernel
private theorem block10 : segment (pieces outer 768) 320 32 = 197545783111144361032 := by decide +kernel
private theorem block11 : segment (pieces outer 768) 352 32 = 198579633832873258159 := by decide +kernel
private theorem block12 : segment (pieces outer 768) 384 32 = 199651533432480263033 := by decide +kernel
private theorem block13 : segment (pieces outer 768) 416 32 = 200763047419115865148 := by decide +kernel
private theorem block14 : segment (pieces outer 768) 448 32 = 201915841170969233503 := by decide +kernel
private theorem block15 : segment (pieces outer 768) 480 32 = 203111686743410883356 := by decide +kernel
private theorem block16 : segment (pieces outer 768) 512 32 = 204352470019431772012 := by decide +kernel
private theorem block17 : segment (pieces outer 768) 544 32 = 205640198152233709577 := by decide +kernel
private theorem block18 : segment (pieces outer 768) 576 32 = 206977007218108300298 := by decide +kernel
private theorem block19 : segment (pieces outer 768) 608 32 = 208365169953857172017 := by decide +kernel
private theorem block20 : segment (pieces outer 768) 640 32 = 209807103392609106648 := by decide +kernel
private theorem block21 : segment (pieces outer 768) 672 32 = 211305376129084177246 := by decide +kernel
private theorem block22 : segment (pieces outer 768) 704 32 = 212862714832142518019 := by decide +kernel
private theorem block23 : segment (pieces outer 768) 736 32 = 214482009467992250688 := by decide +kernel

theorem shortQ_lower : 19779*scale ≤ 100000 * (gridQ outer 768).lo :=
  (congrArg (fun x => 19779*scale ≤ 100000*x) (qLower_correct outer 768)).mpr
    (gather (pieces outer 768)
      block0 block1 block2 block3 block4 block5
      block6 block7 block8 block9 block10 block11
      block12 block13 block14 block15 block16 block17
      block18 block19 block20 block21 block22 block23
      )

theorem shortLambda_upper : 10000 * shortLambda.hi ≤ 6273*scale := by decide +kernel

end SAP.Lower.Box
