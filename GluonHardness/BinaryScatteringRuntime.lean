import GluonHardness.BinaryScatteringFrame

namespace Color.BinaryScatteringPreparation
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
set_option maxHeartbeats 1200000

variable {α : Type} {E : α ↪ List Bool}

@[fun_prop] theorem component_time {p : α → Four} {j : α → ℕ}
    (hp : ComputableInPolyTime p E fourEnc) (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => component (p x) (j x)) E fractionEncoding := by
  unfold component; fun_prop

@[fun_prop] theorem item_time {p : α → Momenta} {i j : α → ℕ}
    (hp : ComputableInPolyTime p E momsEnc) (hi : ComputableInPolyTime i E encUnary)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => item (p x) (i x) (j x)) E fractionEncoding := by
  unfold item; apply component_time <;> fun_prop

@[fun_prop] theorem safe_time {r : α → Fraction} (h : ComputableInPolyTime r E fractionEncoding) :
    ComputableInPolyTime (fun x => nonzeroDen (r x)) E fractionEncoding := by
  unfold nonzeroDen; fun_prop

@[fun_prop] theorem invert_time {r : α → Fraction} (h : ComputableInPolyTime r E fractionEncoding) :
    ComputableInPolyTime (fun x => invert (r x)) E fractionEncoding := by
  unfold invert; fun_prop

@[fun_prop] theorem negative_time {r : α → Fraction} (h : ComputableInPolyTime r E fractionEncoding) :
    ComputableInPolyTime (fun x => negative (r x)) E fractionEncoding := by
  unfold negative; fun_prop

@[fun_prop] theorem isOne_time {r : α → Fraction} (h : ComputableInPolyTime r E fractionEncoding) :
    ComputableInPolyTime (fun x => isOne (r x)) E encBool := by
  unfold isOne; fun_prop

@[fun_prop] theorem mul_time {f g : α → Fraction} (hf : ComputableInPolyTime f E fractionEncoding)
    (hg : ComputableInPolyTime g E fractionEncoding) :
    ComputableInPolyTime (fun x => mulFraction (f x) (g x)) E fractionEncoding := by
  have h := mulFraction_polytime.comp (hf.prod hg)
  exact h

@[fun_prop] theorem sub_time {f g : α → Fraction} (hf : ComputableInPolyTime f E fractionEncoding)
    (hg : ComputableInPolyTime g E fractionEncoding) :
    ComputableInPolyTime (fun x => subFraction (f x) (g x)) E fractionEncoding := by
  have h := subFraction_polytime.comp (hf.prod hg)
  exact h

@[fun_prop] theorem coord_polytime :
    ComputableInPolyTime (fun t : (Momenta×Mask)×ℕ => coord t.1.1 t.1.2 t.2)
      (encPair inputEnc encUnary) fractionEncoding := by
  unfold coord
  apply sumFractions_polytime.comp
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary) <;> fun_prop

@[fun_prop] theorem coord_time {p : α → Momenta} {s : α → Mask} {j : α → ℕ}
    (hp : ComputableInPolyTime p E momsEnc) (hs : ComputableInPolyTime s E maskEnc)
    (hj : ComputableInPolyTime j E encUnary) :
    ComputableInPolyTime (fun x => coord (p x) (s x) (j x)) E fractionEncoding := by
  have h := coord_polytime.comp ((hp.prod hs).prod hj)
  exact h

theorem reciprocal_polytime : ComputableInPolyTime (fun t : Momenta×Mask => reciprocal t.1 t.2)
    inputEnc fractionEncoding := by
  unfold reciprocal; dsimp only; fun_prop

theorem frameEntry_polytime :
    ComputableInPolyTime (fun t : ((Momenta×ℕ)×ℕ)×ℕ => frameEntry t.1.1.1 t.1.1.2 t.1.2 t.2)
      (encPair (encPair (encPair momsEnc encUnary) encUnary) encUnary) fractionEncoding := by
  unfold frameEntry; dsimp only; fun_prop

end Color.BinaryScatteringPreparation
