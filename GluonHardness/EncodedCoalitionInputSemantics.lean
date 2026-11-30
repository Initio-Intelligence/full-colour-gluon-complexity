import GluonHardness.EncodedCoalition
import GluonHardness.CoalitionRibbonGraph
import GluonHardness.EncodedMedialTableSemantics

namespace SourceCountingReduction.EncodedCoalitionInputSemantics
open CoalitionRibbonSplice Color.MedialNetwork
set_option maxHeartbeats 1000000

def input {N M : Nat} (ι : Incidence N M) : EncodedCoalition.Input :=
  ((N,M),List.ofFn (fun d : Fin (M*2) =>
    ((ι (finProdFinEquiv.symm d)).1.val,(ι (finProdFinEquiv.symm d)).2.val)))

theorem input_get {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    (input ι).2.getD (2*d.1.val+d.2.val) (0,0)=((ι d).1.val,(ι d).2.val) := by
  have he : 2*d.1.val+d.2.val=(finProdFinEquiv d).val := by simp [finProdFinEquiv]; omega
  rw [he]
  simp only [input,List.getD,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv d).isLt,Option.getD_some]
  rw [Equiv.symm_apply_apply]

theorem input_nodup {N M : Nat} (ι : Incidence N M) : (input ι).2.Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  apply finProdFinEquiv.symm.injective
  apply ι.injective
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst h)
  · exact Fin.ext (congrArg Prod.snd h)

theorem input_idxOf {N M : Nat} (ι : Incidence N M) (p : Fin N × Fin 3) :
    (input ι).2.idxOf (p.1.val,p.2.val)=2*(ι.symm p).1.val+(ι.symm p).2.val := by
  have hh := List.get_idxOf (input_nodup ι)
    (⟨(finProdFinEquiv (ι.symm p)).val,by simp only [input,List.length_ofFn]; exact (finProdFinEquiv (ι.symm p)).isLt⟩)
  have he : 2*(ι.symm p).1.val+(ι.symm p).2.val=(finProdFinEquiv (ι.symm p)).val := by
    simp [finProdFinEquiv]
    omega
  rw [he]
  simp only [input,List.get_ofFn,Fin.cast] at hh
  change (input ι).2.idxOf
    ((ι (finProdFinEquiv.symm (finProdFinEquiv (ι.symm p)))).1.val,
     (ι (finProdFinEquiv.symm (finProdFinEquiv (ι.symm p)))).2.val)=_ at hh
  rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply] at hh
  exact hh


#print axioms input_get
#print axioms input_nodup
#print axioms input_idxOf
end SourceCountingReduction.EncodedCoalitionInputSemantics
