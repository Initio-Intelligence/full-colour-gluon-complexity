import GluonHardness.ActualWeightedThresholdRuntime

/-! Executable exact score-coefficient recovery. The degree bound, score shift,
weights, class indices and requested coefficient index use unary encodings;
all rational numerators and denominators use binary encodings. The physical
reduction must supply polynomial bounds for these unary parameters. -/
namespace SourceCountingReduction.ActualScoreCounting
set_option maxHeartbeats 300000
open Turing.MultiTapeTM RationalInterpolationRuntime IntegerCoefficientRuntime
open ActualClassedRecovery GaussianRecoveryRuntime

abbrev Parameters := (Nat × Nat) × (Seven Int × List Nat)
abbrev Input := (Nat × Parameters) × List Fraction
abbrev parameterEncoding := encPair (encPair encUnary encUnary)
  (encPair (ActualClassedRecoveryRuntime.sevenEncoding encIntUnary) (encList encUnary))
abbrev inputEncoding := encPair (encPair encUnary parameterEncoding) (encList fractionEncoding)

def node (i : Nat) : Int := (i : Int)+2
def sample (p : Parameters) (ys : List Fraction) (i : Nat) : Sample :=
  let x : Fraction := (node i,1)
  (node i, mulFraction (powerFraction x p.1.1)
    (ActualWeightedThreshold.partition ((x,p.2.1),(0,p.2.2)) ys))
def samples (p : Parameters) (ys : List Fraction) : List Sample :=
  (List.range (p.1.2+1)).map (sample p ys)
def recover (x : Input) : Fraction := coefficient x.1.1 (samples x.1.2 x.2)

/-- A total binary-natural output program; exact-count semantics below ensures
the division is exact on the intended subdivision-count inputs. -/
def recoverNat (x : Input) : Nat := ((recover x).1 / (recover x).2).toNat

attribute [local fun_prop] ActualClassedRecoveryRuntime.powerFraction_polytime
  ActualWeightedThresholdRuntime.partition_polytime IntegerCoefficientRuntime.coefficient_polytime

@[fun_prop] theorem node_polytime : ComputableInPolyTime node encUnary encIntBin := by
  have hc : ComputableInPolyTime (fun i : Nat => (i : Int)) encUnary encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (.of_tidy ComputableTidilyInPolyTime.unary_to_binary)
  exact .of_tidy (ComputableTidilyInPolyTime.intBin_add' hc.tidy
    (show ComputableTidilyInPolyTime (fun _ : Nat => (2 : Int)) encUnary encIntBin by fun_prop))

@[fun_prop] theorem sample_polytime : ComputableInPolyTime
    (fun x : (Parameters × List Fraction) × Nat => sample x.1.1 x.1.2 x.2)
    (encPair (encPair parameterEncoding (encList fractionEncoding)) encUnary) sampleEncoding := by
  let enc := encPair (encPair parameterEncoding (encList fractionEncoding)) encUnary
  have hn : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat => node x.2)
      enc encIntBin := node_polytime.comp (by fun_prop)
  have hx : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat => (node x.2, (1 : Int)))
      enc fractionEncoding := hn.prod (by fun_prop)
  have hshift : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat => x.1.1.1.1)
      enc encUnary := by fun_prop
  have hp : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat =>
      powerFraction (node x.2,1) x.1.1.1.1) enc fractionEncoding := by
    apply (ActualClassedRecoveryRuntime.powerFraction_polytime.comp (hx.prod hshift)).of_enc_eq
    intro x
    rfl
  have hw : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat => x.1.1.2.1)
      enc (ActualClassedRecoveryRuntime.sevenEncoding encIntUnary) := by fun_prop
  have hz : ComputableInPolyTime (fun _ : (Parameters × List Fraction) × Nat => (0 : Int))
      enc encIntUnary := by fun_prop
  have hc : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat => x.1.1.2.2)
      enc (encList encUnary) := by fun_prop
  have hy : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat => x.1.2)
      enc (encList fractionEncoding) := by fun_prop
  have hparams : ComputableInPolyTime (fun x : (Parameters × List Fraction) × Nat =>
      ((((node x.2,1),x.1.1.2.1),(0,x.1.1.2.2)),x.1.2)) enc
      ActualWeightedThresholdRuntime.inputEncoding := by
    exact (((hx.prod hw).prod (hz.prod hc)).prod hy)
  apply (hn.prod (mulFraction_polytime.comp
    (hp.prod (ActualWeightedThresholdRuntime.partition_polytime.comp hparams)))).of_enc_eq
  intro x
  rfl

@[fun_prop] theorem samples_polytime : ComputableInPolyTime
    (fun x : Parameters × List Fraction => samples x.1 x.2)
    (encPair parameterEncoding (encList fractionEncoding)) (encList sampleEncoding) := by
  unfold samples
  fun_prop

theorem recover_polytime : ComputableInPolyTime recover inputEncoding fractionEncoding := by
  unfold recover
  fun_prop

theorem recoverNat_polytime : ComputableInPolyTime recoverNat inputEncoding encNat := by
  have hd := ComputableInPolyTime.intBin_div' recover_polytime.fst' recover_polytime.snd'
  apply (ComputableInPolyTime.intBin_toNat.comp hd).of_enc_eq
  intro x
  rfl

#print axioms node_polytime
#print axioms sample_polytime
#print axioms samples_polytime
#print axioms recover_polytime
#print axioms recoverNat_polytime
end SourceCountingReduction.ActualScoreCounting
