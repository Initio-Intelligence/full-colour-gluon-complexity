import GluonHardness.FlatRationalOutput
import Complexity.Foundations.Data.Nat.PolynomialBound.Closure

namespace Color.FlatResourceParameters
open Turing.MultiTapeTM RoundedPhysicalEvaluator PhysicalCircuitHistory PhysicalRelativeEvaluation
open PhysicalRankStageCertificate PhysicalTreeMagnitude DyadicCircuitEvaluation
def widths (n L k : ℕ) := (precision n L (k+floorBits n L),outputBits n L)
abbrev enc := encPair encUnary (encPair encUnary encUnary)
abbrev pairEnc := encPair encUnary encUnary

theorem widths_time : ComputableInPolyTime (fun x : ℕ×ℕ×ℕ => widths x.1 x.2.1 x.2.2) enc pairEnc := by
  unfold widths precision bits outputBits stageBits inputBits currentBits vertexBits outputDepth layers floorBits
  fun_prop

def wordBound (s : ℕ) := (widths s s s).1+(widths s s s).2+2

theorem wordBound_poly : Cslib.PolynomiallyBounded wordBound := by
  unfold wordBound widths precision bits outputBits stageBits inputBits currentBits vertexBits outputDepth layers floorBits
  fun_prop

theorem widths_mono {n L k s : ℕ} (hn : n≤s) (hL : L≤s) (hk : k≤s) :
    (widths n L k).1≤(widths s s s).1 ∧ (widths n L k).2≤(widths s s s).2 := by
  unfold widths precision bits outputBits stageBits inputBits currentBits vertexBits outputDepth layers floorBits
  constructor <;> dsimp only <;> gcongr

theorem scalar_words {n L k} (v : BoundedPhysicalScalars.Word (widths n L k).1 (widths n L k).2) :
    (encIntBin v.raw).length≤wordBound (n+L+k) := by
  obtain ⟨h₁,h₂⟩ := widths_mono (n:=n) (L:=L) (k:=k) (s:=n+L+k) (by omega) (by omega) (by omega)
  exact (BoundedPhysicalScalars.word_bits v).trans (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 2)

theorem base {n : ℕ} (hn : 1≤n) : 17^n=17^(n-1)*17 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [pow_succ]

end Color.FlatResourceParameters
