import GluonHardness.IntegerCoefficientRuntime

/-! Literal exact interpolation of mixer samples. The port count and sample
indices are unary, observed counts and integer power outputs are binary. No
coefficient, graph compiler, or runtime oracle is executed. -/
namespace SourceCountingReduction.ActualMixerInterpolation
open Turing.MultiTapeTM RationalInterpolationRuntime IntegerCoefficientRuntime
set_option maxHeartbeats 1000000
abbrev Input := Nat×List Nat
abbrev inputEncoding := encPair encUnary (encList encNat)

def node (i : Nat) : Int := (List.replicate (i+1) (3969 : Int)).prod
def normalizer (n i : Nat) : Int := (List.replicate (4*(i+1)*n) (63 : Int)).prod
def sample (n : Nat) (counts : List Nat) (i : Nat) : Sample :=
  (node i,((counts.getD i 0 : Int),normalizer n i))
def samples (x : Input) : List Sample := (List.range (x.1+1)).map (sample x.1 x.2)
def recover (x : Input) : Fraction := coefficient x.1 (samples x)

/-- Exact rational division as unreduced binary integers. -/
def divide (a b : Fraction) : Fraction := (a.1*b.2,a.2*b.1)
def divideNat (a b : Fraction) : Nat := ((divide a b).1/(divide a b).2).toNat
/-- A supplied rational factor can convert the recovered leading coefficient
into a natural count when the separate exact-factor identity is proved. -/
def recoverNat (z : Input×Fraction) : Nat := divideNat (recover z.1) z.2

@[fun_prop] theorem node_polytime : ComputableInPolyTime node encUnary encIntBin := by unfold node; fun_prop
@[fun_prop] theorem normalizer_polytime : ComputableInPolyTime (fun z : Nat×Nat=>normalizer z.1 z.2)
    (encPair encUnary encUnary) encIntBin := by unfold normalizer; fun_prop
@[fun_prop] theorem sample_polytime : ComputableInPolyTime (fun z : Input×Nat=>sample z.1.1 z.1.2 z.2)
    (encPair inputEncoding encUnary) sampleEncoding := by unfold sample; fun_prop
@[fun_prop] theorem samples_polytime : ComputableInPolyTime samples inputEncoding (encList sampleEncoding) := by
  unfold samples
  fun_prop

attribute [local irreducible] IntegerCoefficientRuntime.coefficient samples

theorem recover_polytime : ComputableInPolyTime recover inputEncoding fractionEncoding :=
  coefficient_polytime.comp ((ComputableInPolyTime.fst encUnary (encList encNat)).prod samples_polytime)

attribute [local irreducible] recover

@[fun_prop] theorem divide_polytime : ComputableInPolyTime (fun z : Fraction×Fraction=>divide z.1 z.2)
    (encPair fractionEncoding fractionEncoding) fractionEncoding := by unfold divide; fun_prop
@[fun_prop] theorem divideNat_polytime : ComputableInPolyTime (fun z : Fraction×Fraction=>divideNat z.1 z.2)
    (encPair fractionEncoding fractionEncoding) encNat := by
  have hd := ComputableInPolyTime.intBin_div' divide_polytime.fst' divide_polytime.snd'
  exact ComputableInPolyTime.intBin_toNat.comp hd

attribute [local irreducible] divideNat

theorem recoverNat_polytime : ComputableInPolyTime recoverNat (encPair inputEncoding fractionEncoding) encNat :=
  divideNat_polytime.comp ((recover_polytime.comp (ComputableInPolyTime.fst inputEncoding fractionEncoding)).prod
    (ComputableInPolyTime.snd inputEncoding fractionEncoding))

#print axioms recover_polytime
#print axioms recoverNat_polytime
end SourceCountingReduction.ActualMixerInterpolation
