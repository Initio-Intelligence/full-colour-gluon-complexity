import GluonHardness.EncodedCountingGlobalRotationBase
import GluonHardness.EncodedCountingGlobalRotationCuts
import GluonHardness.EncodedCountingGlobalRotationSplice
import GluonHardness.EncodedCountingGlobalGraphRibbon
import GluonHardness.CountingGlobalRibbonGraph

/-! The actual executed table is the exact numbered rotation of the global
counting ribbon. The lookup theorem needs only a positive strip length; the
GraphRibbon specialization uses the genuine source Euler certificate. -/
namespace EncodedCountingGlobalRotationCorrect
open EncodedCountingGlobalRotation EncodedCountingGlobalRotationCoordinates
open CoalitionRibbonSplice Color.MedialNetwork Color.RibbonEuler
open SourceCountingReduction.EncodedCoalitionInputSemantics CountingGlobalRibbonEnumeration
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem compile_length (ι : Incidence N M) (r : Nat) :
    (compile (input ι,r)).length=CountingGlobalGraphCore.edgeCount N M r*2 := by
  simp only [compile,List.length_map,List.length_range]
  change 2*EncodedCountingGlobalGraph.edgeCount (((N,M),_),r)=_
  rw [EncodedCountingGlobalGraphSemantics.edgeCount_eq]
  omega

theorem compile_raw (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (d : CountingGlobalRibbonCuts.D N M r) :
    (compile (input ι,r)).getD (number N M r d) 0=
      number N M r (CountingGlobalRibbonSplice.rotation ι r hr d) := by
  have hd : number N M r d<2*EncodedCountingGlobalGraph.edgeCount (input ι,r) := by
    have h := (finProdFinEquiv (dartEnumeration N M r d)).isLt
    change number N M r d<CountingGlobalGraphCore.edgeCount N M r*2 at h
    change number N M r d<2*EncodedCountingGlobalGraph.edgeCount (((N,M),_),r)
    rw [EncodedCountingGlobalGraphSemantics.edgeCount_eq]
    omega
  have hcut := EncodedCountingGlobalRotationCuts.cutCode_eq ι r hr
  have hs := EncodedCountingGlobalRotationSplice.spliceInverse_eq ι r hr hcut d
  change spliceInverse (input ι,r) (number N M r d)=
    number N M r ((CountingGlobalRibbonSplice.splice ι r hr).symm d) at hs
  rw [List.getD_eq_getElem _ _ (by simpa only [compile,List.length_map,List.length_range] using hd)]
  simp only [compile,List.getElem_map,List.getElem_range]
  rw [hs]
  change baseNext (((N,M),_),r) (number N M r _)=_
  rw [EncodedCountingGlobalRotationBase.base_number]
  rfl

theorem compile_lookup (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (d : Dart (CountingGlobalGraphCore.edgeCount N M r)) :
    (compile (input ι,r)).getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv (CountingGlobalRibbonEuler.standardRotation ι r hr d)).val := by
  obtain ⟨d,rfl⟩ := (dartEnumeration N M r).surjective d
  have h := compile_raw ι r hr d
  simpa only [number,CountingGlobalRibbonEuler.enumeration_rotation] using h

theorem compile_eq (ι : Incidence N M) (r : Nat) (hr : 0<r) :
    compile (input ι,r)=Color.EncodedMedialTableSemantics.rotationTable
      (CountingGlobalRibbonEuler.standardRotation ι r hr) :=
  EncodedCountingGlobalGraphRibbon.rotation_eq _ _ (compile_length ι r) (compile_lookup ι r hr)

theorem ribbon_lookup (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (Color.RibbonEuler.selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ)
    (d : Dart (CountingGlobalGraphCore.edgeCount N M r)) :
    (compile (input ι,r)).getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv ((CountingGlobalRibbonGraph.ribbon ι r hr hsource).rotation d)).val :=
  compile_lookup ι r hr d

end EncodedCountingGlobalRotationCorrect
