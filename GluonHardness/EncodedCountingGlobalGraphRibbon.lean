import GluonHardness.EncodedCountingGlobalGraphRuntime
import GluonHardness.EncodedCountingGlobalGraphSemantics
import GluonHardness.ActualCoalitionEvaluatorSemantics

/-! Native packaging of the checked global graph data and a supplied rotation
table. Correctness requires exact rotation lookup, not output planarity. The
topology producer must supply this table and its genuine GraphRibbon. -/
namespace EncodedCountingGlobalGraphRibbon
open Turing.MultiTapeTM SourceCountingReduction CountingGlobalGraphCore
open Color.MedialNetwork VariableSubdivision
set_option maxHeartbeats 500000
abbrev Input := EncodedCountingGlobalGraph.Input × List Nat
abbrev inputEncoding := encPair EncodedCountingGlobalGraph.inputEncoding (encList encUnary)

def compile (x : Input) : EncodedCoalition.Output :=
  let z := EncodedCountingGlobalGraph.compile x.1
  (z.1,(z.2.1,(z.2.2,x.2)))

attribute [local irreducible] EncodedCountingGlobalGraph.compile

@[fun_prop] theorem compile_polytime : ComputableInPolyTime compile inputEncoding
    EncodedCoalitionRuntime.outputEncoding := by
  unfold compile
  fun_prop

theorem rotation_eq {e : Nat} (σ : Equiv.Perm (Dart e)) (table : List Nat)
    (hl : table.length=e*2)
    (ht : ∀d : Dart e,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (σ d)).val) :
    table=Color.EncodedMedialTableSemantics.rotationTable σ := by
  apply List.ext_getElem
  · simpa [Color.EncodedMedialTableSemantics.rotationTable] using hl
  · intro i hi hj
    have hi' : i<e*2 := by omega
    have h := ht (finProdFinEquiv.symm ⟨i,hi'⟩)
    simp only [Equiv.apply_symm_apply] at h
    rw [List.getElem_eq_getD 0]
    simpa [Color.EncodedMedialTableSemantics.rotationTable] using h

theorem compile_eq (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (rotation : List Nat) (incidence : List (Nat×Nat))
    (ht : ∀d : Fin M × Fin 2,incidence.getD (finProdFinEquiv d).val (0,0)=((ι d).1.val,(ι d).2.val))
    (R : GraphRibbon (graph ι r hr))
    (hl : rotation.length=edgeCount N M r*2)
    (hrot : ∀d : Dart (edgeCount N M r),rotation.getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv (R.rotation d)).val) :
    compile ((((N,M),incidence),r),rotation)=ActualCoalitionEvaluatorSemantics.data (graph ι r hr) (classes r) R := by
  simp only [compile,EncodedCountingGlobalGraphSemantics.compile_eq ι r hr incidence ht]
  rw [rotation_eq R.rotation rotation hl hrot]
  rfl

end EncodedCountingGlobalGraphRibbon
