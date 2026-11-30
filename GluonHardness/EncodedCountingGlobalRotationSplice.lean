import GluonHardness.EncodedCountingGlobalRotationCoarse
import GluonHardness.EncodedCountingGlobalRotationTables
import GluonHardness.CountingGlobalRibbonEnumeration
import GluonHardness.CountingGlobalRibbonSplice

/-! Numeric cut-list search implements the inverse supported splice. The sole
local premise identifies each executed cut code with its actual numbered dart. -/
noncomputable section
namespace EncodedCountingGlobalRotationSplice
open CountingGlobalRibbonCuts CountingGlobalRibbonEnumeration
open CoalitionRibbonSplice Color.MedialNetwork
open SourceCountingReduction.EncodedCoalitionInputSemantics
open EncodedCountingGlobalRotation EncodedCountingGlobalRotationTables
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def number (N M r : Nat) (d : D N M r) : Nat :=
  (finProdFinEquiv (dartEnumeration N M r d)).val

theorem number_injective (N M r : Nat) : Function.Injective (number N M r) :=
  Fin.val_injective.comp (finProdFinEquiv.injective.comp (dartEnumeration N M r).injective)

def cutNumber (N M r : Nat) (hr : 0<r) (i : Fin (3*N+4*M)) : Nat :=
  number N M r (CountingGlobalRibbonCuts.enumeration N M r hr
    ((CountingCoarseEnumeration.enumeration N M).symm i)).val

theorem cutNumber_injective (N M r : Nat) (hr : 0<r) : Function.Injective (cutNumber N M r hr) :=
  (number_injective N M r).comp (Subtype.val_injective.comp
    ((CountingGlobalRibbonCuts.enumeration N M r hr).injective.comp
      (CountingCoarseEnumeration.enumeration N M).symm.injective))

theorem cutCodes_eq (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (hcut : ∀q,cutCode (input ι,r) (CountingCoarseEnumeration.enumeration N M q).val=
      number N M r (CountingGlobalRibbonCuts.enumeration N M r hr q).val) :
    cutCodes (input ι,r)=List.ofFn (cutNumber N M r hr) := by
  apply List.ext_getElem
  · simp only [cutCodes,List.length_map,List.length_range,List.length_ofFn]
    rfl
  · intro i hi hj
    have hin : i<3*N+4*M := by simpa only [List.length_ofFn] using hj
    have h := hcut ((CountingCoarseEnumeration.enumeration N M).symm ⟨i,hin⟩)
    rw [Equiv.apply_symm_apply] at h
    simpa only [cutCodes,List.getElem_map,List.getElem_range,List.getElem_ofFn,cutNumber] using h

theorem spliceInverse_eq (ι : Incidence N M) (r : Nat) (hr : 0<r)
    (hcut : ∀q,cutCode (input ι,r) (CountingCoarseEnumeration.enumeration N M q).val=
      number N M r (CountingGlobalRibbonCuts.enumeration N M r hr q).val)
    (d : D N M r) :
    spliceInverse (input ι,r) (number N M r d)=
      number N M r ((CountingGlobalRibbonSplice.splice ι r hr).symm d) := by
  have hc := cutCodes_eq ι r hr hcut
  by_cases hd : d∈selected N M r
  · obtain ⟨q,hq⟩ := (CountingGlobalRibbonCuts.enumeration N M r hr).surjective ⟨d,hd⟩
    have he : (CountingGlobalRibbonCuts.enumeration N M r hr q).val=d := congrArg Subtype.val hq
    rw [←he]
    have hi := idxOf_ofFn (cutNumber N M r hr) (cutNumber_injective N M r hr)
      (CountingCoarseEnumeration.enumeration N M q)
    simp only [cutNumber,Equiv.symm_apply_apply] at hi
    simp only [spliceInverse,hc,hi,List.length_ofFn]
    rw [ite_eq_left (CountingCoarseEnumeration.enumeration N M q).isLt,
      EncodedCountingGlobalRotationCoarse.coarseInverse_eq]
    rw [List.getD_ofFn_of_lt _ (CountingCoarseEnumeration.enumeration N M
      ((CountingCoarseBoundary.splice ι).symm q)).isLt]
    change number N M r (CountingGlobalRibbonCuts.enumeration N M r hr
      ((CountingCoarseEnumeration.enumeration N M).symm
        (CountingCoarseEnumeration.enumeration N M ((CountingCoarseBoundary.splice ι).symm q)))).val=_
    rw [Equiv.symm_apply_apply]
    rw [CountingGlobalRibbonSplice.splice,Equiv.Perm.extendDomain_symm,
      Equiv.Perm.extendDomain_apply_image]
  · have hn : number N M r d∉List.ofFn (cutNumber N M r hr) := by
      intro hm
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
      have he := number_injective N M r hi
      exact hd (he ▸ (CountingGlobalRibbonCuts.enumeration N M r hr
        ((CountingCoarseEnumeration.enumeration N M).symm i)).property)
    simp only [spliceInverse,hc]
    rw [List.idxOf_eq_length_iff.mpr hn,ite_eq_right (Nat.lt_irrefl _)]
    rw [CountingGlobalRibbonSplice.splice,Equiv.Perm.extendDomain_symm,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ hd]

#print axioms spliceInverse_eq
end EncodedCountingGlobalRotationSplice
