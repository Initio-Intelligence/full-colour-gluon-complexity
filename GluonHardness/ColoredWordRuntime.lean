import GluonHardness.QueryFamilyRuntime
import GluonHardness.EncodedColoredWord

/-! Concrete polynomial-time compilation of explicit labeled endpoint tables. -/
namespace SourceCountingReduction.ColoredWordRuntime
open Turing.MultiTapeTM EncodedColoredWord

abbrev endpointEncoding := encPair encUnary encUnary
abbrev edgeEncoding := encPair encUnary endpointEncoding
abbrev tableEncoding := encList edgeEncoding
abbrev wordEncoding := encList endpointEncoding

@[fun_prop] theorem layer_polytime : ComputableInPolyTime
    (fun p : List Edge × Nat => layer p.1 p.2)
    (encPair tableEncoding encUnary) wordEncoding := by
  unfold layer
  fun_prop

@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile tableEncoding wordEncoding := by
  unfold compile
  fun_prop

#print axioms layer_polytime
#print axioms compile_polytime
end SourceCountingReduction.ColoredWordRuntime
