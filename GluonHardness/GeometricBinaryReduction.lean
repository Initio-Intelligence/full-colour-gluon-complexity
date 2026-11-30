import GluonHardness.GeometricPrecisionBits
import GluonHardness.ActualWeightedThresholdRuntime
import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

namespace GeometricHamiltonian.BinaryReduction
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime ActualWeightedThreshold
open Labels ActualWeightedThresholdRuntime
set_option maxHeartbeats 1500000
abbrev Edge := ℤ × ℤ
abbrev Graph := List Edge
abbrev Point := Fraction × Fraction
abbrev Query := List Point × ℕ
abbrev graphEnc := encList (encPair encIntBin encIntBin)
abbrev pointEnc := encPair fractionEncoding fractionEncoding
abbrev queryEnc := encPair (encList pointEnc) encUnary

def D (m : ℕ) : ℤ := 2^exponent m
def coordinates (m : ℕ) (e : Edge) : Edge :=
  ((D m+1)*(e.1+e.2+2),(D m-1)*(e.1-e.2))
def query (g : Graph) (i : ℕ) : Query :=
  (g.map (fun e =>
    let p := coordinates g.length e
    let d := 2*D g.length
    ((p.1,d),(((i:ℤ)+1)*p.2,d))),bits g.length)
def integerNode (i : ℕ) : ℤ := ((i:ℤ)+1)^2

def difference (g : Graph) (u : ℤ) (i j : ℕ) : Fraction :=
  let m := g.length
  let a := coordinates m (g.getD i (0,0))
  let b := coordinates m (g.getD j (0,0))
  if i<j then ((a.1-b.1)^2+u*(a.2-b.2)^2,(2*D m)^2) else (1,1)

def denom (g : Graph) (u : ℤ) : Fraction :=
  let indices := List.range g.length
  productFractions (indices.map (fun i =>
    productFractions (indices.map (difference g u i))))

def sample (g : Graph) (a : List Fraction) (i : ℕ) : Sample :=
  let n := integerNode i
  (n,GaussianRecoveryRuntime.mulFraction (denom g n) (a.getD i (0,1)))

def recovered (g : Graph) (a : List Fraction) : Fraction :=
  let m := g.length
  let x := RationalInterpolationRuntime.interpolate (-1) ((List.range (m.choose 2+1)).map (sample g a))
  let d := denom g (-1)
  (x.1*d.2,x.2*d.1*D m^m)

def verdict (g : Graph) (a : List Fraction) : Bool :=
  !(lessEqual (recovered g a) (1,2*((g.length:ℤ)^2)^g.length))

def run (oracle : Query → Fraction) (g : Graph) : Bool :=
  verdict g ((List.range (g.length.choose 2+1)).map (fun i => oracle (query g i)))

@[fun_prop] theorem pairs_time {α : Type} {E : α ↪ List Bool} {m : α → ℕ}
    (h : ComputableInPolyTime m E encUnary) : ComputableInPolyTime (fun x => (m x).choose 2) E encUnary := by
  simp only [Nat.choose_two_right]
  apply ComputableInPolyTime.unary_div_const 2 |>.comp
  fun_prop

@[fun_prop] theorem label_time {α : Type} {E : α ↪ List Bool} {m : α → ℕ}
    (h : ComputableInPolyTime m E encUnary) : ComputableInPolyTime (fun x => labelBits (m x)) E encUnary := by
  unfold labelBits; simp only [Nat.log2_eq_log_two]
  have hl := (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_log_two).comp h
  fun_prop

@[fun_prop] theorem exponent_time {α : Type} {E : α ↪ List Bool} {m : α → ℕ}
    (h : ComputableInPolyTime m E encUnary) : ComputableInPolyTime (fun x => exponent (m x)) E encUnary := by
  unfold exponent; fun_prop

@[fun_prop] theorem bits_time {α : Type} {E : α ↪ List Bool} {m : α → ℕ}
    (h : ComputableInPolyTime m E encUnary) : ComputableInPolyTime (fun x => bits (m x)) E encUnary := by
  unfold bits; fun_prop

@[fun_prop] theorem D_time {α : Type} {E : α ↪ List Bool} {m : α → ℕ}
    (h : ComputableInPolyTime m E encUnary) : ComputableInPolyTime (fun x => D (m x)) E encIntBin := by
  unfold D; fun_prop

@[fun_prop] theorem coordinates_time {α : Type} {E : α ↪ List Bool} {m : α → ℕ} {e : α → Edge}
    (h : ComputableInPolyTime m E encUnary) (he : ComputableInPolyTime e E (encPair encIntBin encIntBin)) :
    ComputableInPolyTime (fun x => coordinates (m x) (e x)) E (encPair encIntBin encIntBin) := by
  unfold coordinates; fun_prop

@[fun_prop] theorem query_time : ComputableInPolyTime (fun x : Graph×ℕ => query x.1 x.2)
    (encPair graphEnc encUnary) queryEnc := by
  unfold query; fun_prop

@[fun_prop] theorem difference_time : ComputableInPolyTime (fun x : ((Graph×ℤ)×ℕ)×ℕ =>
    difference x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair graphEnc encIntBin) encUnary) encUnary) fractionEncoding := by
  unfold difference; fun_prop

@[fun_prop] theorem denom_time : ComputableInPolyTime (fun x : Graph×ℤ => denom x.1 x.2)
    (encPair graphEnc encIntBin) fractionEncoding := by
  unfold denom
  apply productFractions_polytime.comp
  apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · apply productFractions_polytime.comp
    apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · exact difference_time

@[fun_prop] theorem denom_comp {α : Type} {E : α ↪ List Bool} {g : α → Graph} {z : α → ℤ}
    (hg : ComputableInPolyTime g E graphEnc) (hz : ComputableInPolyTime z E encIntBin) :
    ComputableInPolyTime (fun x => denom (g x) (z x)) E fractionEncoding := by
  have h := denom_time.comp (hg.prod hz)
  exact h

@[fun_prop] theorem sample_time : ComputableInPolyTime (fun x : (Graph×List Fraction)×ℕ =>
    sample x.1.1 x.1.2 x.2) (encPair (encPair graphEnc (encList fractionEncoding)) encUnary) sampleEncoding := by
  unfold sample GaussianRecoveryRuntime.mulFraction integerNode; fun_prop

@[fun_prop] theorem recovered_time : ComputableInPolyTime (fun x : Graph×List Fraction => recovered x.1 x.2)
    (encPair graphEnc (encList fractionEncoding)) fractionEncoding := by
  let E := encPair graphEnc (encList fractionEncoding)
  have samples : ComputableInPolyTime (fun x : Graph×List Fraction =>
      (List.range (x.1.length.choose 2+1)).map (sample x.1 x.2)) E (encList sampleEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · exact sample_time
  have interp0 := interpolate_polytime.comp ((show ComputableInPolyTime (fun _ : Graph×List Fraction => (-1:ℤ)) E encIntBin from .const _).prod samples)
  have interp : ComputableInPolyTime (fun x : Graph×List Fraction => RationalInterpolationRuntime.interpolate (-1)
      ((List.range (x.1.length.choose 2+1)).map (sample x.1 x.2))) E fractionEncoding := interp0
  have hd : ComputableInPolyTime (fun x : Graph×List Fraction => denom x.1 (-1)) E fractionEncoding := by
    apply denom_comp <;> fun_prop
  have hn : ComputableInPolyTime (fun x : Graph×List Fraction => x.1.length) E encUnary := by dsimp [E]; fun_prop
  have num := ComputableInPolyTime.intBin_mul' interp.fst' hd.snd'
  have den := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_mul' interp.snd' hd.fst')
    (ComputableInPolyTime.intBin_pow' (D_time hn) hn)
  exact num.prod den

@[fun_prop] theorem verdict_time : ComputableInPolyTime (fun x : Graph×List Fraction => verdict x.1 x.2)
    (encPair graphEnc (encList fractionEncoding)) encBool := by
  unfold verdict
  have hh : ComputableInPolyTime (fun x : Graph×List Fraction => ((1:ℤ),2*((x.1.length:ℤ)^2)^x.1.length))
      (encPair graphEnc (encList fractionEncoding)) fractionEncoding := by
    have hn : ComputableInPolyTime (fun x : Graph×List Fraction => x.1.length) (encPair graphEnc (encList fractionEncoding)) encUnary := by fun_prop
    have hi : ComputableInPolyTime (fun x : Graph×List Fraction => (x.1.length:ℤ)) (encPair graphEnc (encList fractionEncoding)) encIntBin := ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)
    have hp := ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.intBin_pow' hi (ComputableInPolyTime.const 2)) hn
    exact (ComputableInPolyTime.const 1).prod (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const 2) hp)
  have h := ComputableInPolyTime.bool_not.comp (lessEqual_polytime.comp (recovered_time.prod hh))
  exact h

theorem run_polytime (oracle : Query → Fraction) (ho : ComputableInPolyTime oracle queryEnc fractionEncoding) :
    ComputableInPolyTime (run oracle) graphEnc encBool := by
  unfold run
  have answers : ComputableInPolyTime (fun g : Graph => (List.range (g.length.choose 2+1)).map (fun i => oracle (query g i)))
      graphEnc (encList fractionEncoding) := by
    apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · exact ho.comp query_time
  have h := verdict_time.comp ((show ComputableInPolyTime (fun g : Graph => g) graphEnc graphEnc by fun_prop).prod answers)
  exact h

end GeometricHamiltonian.BinaryReduction
