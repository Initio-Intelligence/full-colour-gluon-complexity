import GluonHardness.EncodedCountingColorMixerStripEndpoints
import GluonHardness.EncodedCountingColorMixerStripRotation
import GluonHardness.EncodedCountingColorMixerStripClasses
import GluonHardness.ActualCoalitionEvaluatorSemantics
import GluonHardness.EncodedCoalitionRuntime

/-! Whole-list equality to the checked ribbon's physical-evaluator data.
Both binary output and the evaluator's unary intermediate representation have
native polynomial runtime from the unary strip length. -/
namespace EncodedCountingColorMixerStripData
open Turing.MultiTapeTM Cslib.Complexity
open CountingColorMixerStripGraph
open EncodedCountingColorMixerStripEndpoints EncodedCountingColorMixerStripRotation
open EncodedCountingColorMixerStripClasses
open SourceCountingReduction
set_option maxHeartbeats 1000000

abbrev binaryDataEncoding := encPair encNat
  (encPair (encList EncodedCountingColorMixerStrip.edgeEncoding)
    (encPair (encList encNat) (encList encNat)))

def data (n : Nat) : EncodedCoalition.Output :=
  (8+6*n,(EncodedCountingColorMixerStrip.edges n,
    (EncodedCountingColorMixerStrip.classes n,EncodedCountingColorMixerStrip.rotation n)))

theorem data_binary_polytime : ComputableInPolyTime data encUnary binaryDataEncoding := by
  have ht : ComputableInPolyTime
      (fun n=>(EncodedCountingColorMixerStrip.classes n,EncodedCountingColorMixerStrip.rotation n))
      encUnary (encPair (encList encNat) (encList encNat)) :=
    EncodedCountingColorMixerStrip.classes_polytime.pair EncodedCountingColorMixerStrip.rotation_polytime
  have he : ComputableInPolyTime
      (fun n=>(EncodedCountingColorMixerStrip.edges n,
        (EncodedCountingColorMixerStrip.classes n,EncodedCountingColorMixerStrip.rotation n)))
      encUnary (encPair (encList EncodedCountingColorMixerStrip.edgeEncoding)
        (encPair (encList encNat) (encList encNat))) := EncodedCountingColorMixerStrip.edges_polytime.pair ht
  exact (ComputableInPolyTime.unary_to_binary.comp (show ComputableInPolyTime
    (fun n=>8+6*n) encUnary encUnary by fun_prop)).pair he

theorem data_polytime : ComputableInPolyTime data encUnary EncodedCoalitionRuntime.outputEncoding := by
  have he : ComputableInPolyTime EncodedCountingColorMixerStrip.edges encUnary
      (encList (encPair encUnary encUnary)) := by
    unfold EncodedCountingColorMixerStrip.edges
    fun_prop
  have hc : ComputableInPolyTime EncodedCountingColorMixerStrip.classes encUnary (encList encUnary) := by
    unfold EncodedCountingColorMixerStrip.classes
    fun_prop
  have hr : ComputableInPolyTime EncodedCountingColorMixerStrip.rotation encUnary (encList encUnary) := by
    unfold EncodedCountingColorMixerStrip.rotation
    apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
    · fun_prop
    · exact EncodedCountingColorMixerStrip.next_unary_polytime
  unfold data
  fun_prop

theorem list_eq_of_lookup {α : Type*} {m : Nat} (xs : List α) (default : α) (f : Fin m → α)
    (hl : xs.length=m) (hg : ∀i : Fin m,xs.getD i.val default=f i) : xs=List.ofFn f := by
  apply List.ext_getElem
  · simpa using hl
  · intro i hi hj
    have hi' : i<m := by omega
    have hh := hg ⟨i,hi'⟩
    simpa only [List.getD_eq_getElem _ _ hi,List.getElem_ofFn] using hh

theorem edges_eq (n : Nat) : EncodedCountingColorMixerStrip.edges n=
    EncodedSubdivisionEnumeration.edgeValues (graph n) :=
  list_eq_of_lookup _ (0,0) _ (edges_length n) (edges_lookup n)

theorem classes_eq (n : Nat) : EncodedCountingColorMixerStrip.classes n=
    List.ofFn (fun i=>(CountingColorMixerStripGraph.classes n i).val) :=
  list_eq_of_lookup _ 0 _ (classes_length n) (classes_lookup n)

theorem rotation_eq (n : Nat) : EncodedCountingColorMixerStrip.rotation n=
    Color.EncodedMedialTableSemantics.rotationTable (ribbon n).rotation := by
  apply list_eq_of_lookup _ 0
  · rw [rotation_length,edgeCount_eq]; omega
  · intro i
    simpa only [Equiv.apply_symm_apply] using rotation_lookup n (finProdFinEquiv.symm i)

theorem data_eq (n : Nat) : data n=ActualCoalitionEvaluatorSemantics.data
    (graph n) (CountingColorMixerStripGraph.classes n) (ribbon n) := by
  simp only [data,ActualCoalitionEvaluatorSemantics.data,edges_eq,classes_eq,rotation_eq,vertexCount_eq]

#print axioms data_polytime
#print axioms data_eq
end EncodedCountingColorMixerStripData
