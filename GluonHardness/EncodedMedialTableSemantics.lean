import GluonHardness.EncodedMedialTable
import GluonHardness.EncodedChainTableSemantics
import GluonHardness.MedialNetwork
noncomputable section
namespace Color.EncodedMedialTableSemantics
open MedialNetwork EncodedGadgetTableSemantics
set_option maxHeartbeats 200000
set_option maxRecDepth 2000

def rotationTable {m : ℕ} (σ : Equiv.Perm (Dart m)) : List Nat :=
  List.ofFn (fun d : Fin (m*2) => (finProdFinEquiv (σ (finProdFinEquiv.symm d))).val)

theorem rotationTable_get {m : ℕ} (σ : Equiv.Perm (Dart m)) (d : Fin (m*2)) :
    ((rotationTable σ)[d.val]?).getD 0 =
      (finProdFinEquiv (σ (finProdFinEquiv.symm d))).val := by
  simp only [rotationTable,List.getElem?_ofFn,dif_pos d.isLt,Option.getD_some]

theorem medial_endpoint {m : ℕ} (σ : Equiv.Perm (Dart m)) (d : Dart m) (s : Fin 2) :
    (medialWiring σ).symm (finProdFinEquiv d,s) =
      (portSplit m).symm ((if s=0 then d else σ d),s) := by
  unfold medialWiring
  simp only [Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
    Equiv.symm_apply_apply,Equiv.refl_symm,Equiv.refl_apply,Prod.map_apply]
  exact congrArg (portSplit m).symm (show (beforeRotate σ).symm (d,s) =
    (if s=0 then d else σ d,s) from rfl)

theorem wireRecord_eq {m : ℕ} (σ : Equiv.Perm (Dart m)) (d : Fin (m*2)) :
    EncodedMedialTable.wireRecord (rotationTable σ) d.val =
      ((((medialWiring σ).symm (d,0)).1.val,((medialWiring σ).symm (d,0)).2.val),
       (((medialWiring σ).symm (d,1)).1.val,((medialWiring σ).symm (d,1)).2.val)) := by
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective d
  rw [medial_endpoint,medial_endpoint]
  simp only [EncodedMedialTable.wireRecord,rotationTable_get,Equiv.symm_apply_apply]
  generalize σ (i,s) = next
  rcases next with ⟨j,t⟩
  fin_cases s <;> fin_cases t <;>
    simp [finProdFinEquiv,portSplit,localPort] <;> omega

theorem wires_eq_table {m : ℕ} (σ : Equiv.Perm (Dart m)) :
    EncodedMedialTable.wires m (rotationTable σ) = wireTable (medialWiring σ) := by
  unfold EncodedMedialTable.wires
  rw [←map_finRange_val,List.map_map]
  conv_rhs => rw [wireTable,List.ofFn_eq_map]
  apply List.map_congr_left
  intro d _
  exact wireRecord_eq σ d

theorem compile_eq_queryWord {m : ℕ} (σ : Equiv.Perm (Dart m)) (n : ℕ) :
    EncodedMedialTable.compile m n (rotationTable σ) =
      EncodedColoredWordSemantics.encodeWord
        (EncodedColoredWordSemantics.queryWord (medialWiring σ) n) := by
  unfold EncodedMedialTable.compile
  rw [wires_eq_table,EncodedChainTableSemantics.compile_eq_queryWord]

theorem compile_length {m : ℕ} (σ : Equiv.Perm (Dart m)) (n : ℕ) :
    (EncodedMedialTable.compile m n (rotationTable σ)).length =
      (m*(n+1))*7+(m*(n*2)+m*2) := by
  unfold EncodedMedialTable.compile
  rw [wires_eq_table,EncodedChainTableSemantics.compile_length]

#print axioms rotationTable_get
#print axioms medial_endpoint
#print axioms wireRecord_eq
#print axioms wires_eq_table
#print axioms compile_eq_queryWord
#print axioms compile_length
end Color.EncodedMedialTableSemantics
