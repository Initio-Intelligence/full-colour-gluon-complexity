import GluonHardness.CubicRegularizerRibbonAnchored
import GluonHardness.EncodedRegularizerRotationBounds

noncomputable section
namespace SourceCountingReduction.CubicRegularizerRibbon
open Color.MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedCNFIndependent ISRegularizerSemantics
open EncodedRegularizerRotation
variable {N m : Nat} {g : EdgeList N m}

theorem code_old (d : Dart m) :
    (finProdFinEquiv (dartEnumeration m (.inl d))).val=(finProdFinEquiv d).val := rfl

theorem code_new (d : Dart 8) :
    (finProdFinEquiv (dartEnumeration m (.inr d))).val=m*2+(finProdFinEquiv d).val := by
  simp [dartEnumeration_new,finProdFinEquiv]
  omega

theorem tile_code (d : Dart 8) :
    (finProdFinEquiv (Tile.rotation d)).val=tileNext.getD (finProdFinEquiv d).val 0 := by
  rcases d with ⟨i,s⟩
  fin_cases i <;> fin_cases s <;> decide +kernel

theorem standard_rotation_lookup (R : GraphRibbon g) (a : Dart m) (table : List Nat)
    (ht : ∀d : Dart m,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val)
    (d : Dart (m+8)) :
    attachNext m (finProdFinEquiv a).val table (finProdFinEquiv d).val=
      (finProdFinEquiv (standardRotation R a d)).val := by
  obtain ⟨d,rfl⟩ := (dartEnumeration m).surjective d
  rw [←dartEnumeration_rotation]
  cases d with
  | inl d =>
    rw [code_old,rotation_inl]
    have hd := (finProdFinEquiv d).isLt
    have he : (finProdFinEquiv (R.rotation d)).val=(finProdFinEquiv a).val ↔ R.rotation d=a :=
      (Fin.val_injective.comp finProdFinEquiv.injective).eq_iff
    unfold attachNext
    rw [if_pos hd,ht]
    dsimp only
    by_cases hh : R.rotation d=a
    · rw [if_pos hh,if_pos (he.mpr hh),code_new]
      rfl
    · rw [if_neg hh,if_neg (fun h=>hh (he.mp h)),code_old]
  | inr d =>
    rw [code_new,rotation_inr]
    have hlt : ¬m*2+(finProdFinEquiv d).val<m*2 := by omega
    have he : (finProdFinEquiv d).val=14 ↔ d=Tile.terminal := by
      have hh : (finProdFinEquiv Tile.terminal).val=14 := rfl
      rw [←hh]
      exact (Fin.val_injective.comp finProdFinEquiv.injective).eq_iff
    unfold attachNext
    rw [if_neg hlt,Nat.add_sub_cancel_left]
    by_cases hh : d=Tile.terminal
    · rw [if_pos hh,if_pos (he.mpr hh),code_old]
    · rw [if_neg hh,if_neg (fun h=>hh (he.mp h)),code_new,tile_code]

def appendDarts (N : Nat) (es : List Edge) (v : Nat) :
    Dart (appendEdges N es v).length ≃ Dart (es.length+8) :=
  GraphRibbonTransport.edgeDarts (appendIndex N es v) (fun _=>false)

theorem appendDarts_code (N : Nat) (es : List Edge) (v : Nat) (d : Dart (appendEdges N es v).length) :
    (finProdFinEquiv (appendDarts N es v d)).val=(finProdFinEquiv d).val := rfl

theorem append_rotation_commutes (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (v : Fin N) (a : Dart es.length) (ha : R.label a=v)
    (d : Dart (appendEdges N es v.val).length) :
    appendDarts N es v.val ((appendRibbonAt N es h R v a ha).rotation d)=
      standardRotation R a (appendDarts N es v.val d) :=
  GraphRibbonTransport.rotation_commutes _ _ d

theorem append_table_lookup (N : Nat) (es : List Edge) (h : Valid N es)
    (R : GraphRibbon (listedGraph N es h)) (v : Fin N) (a : Dart es.length) (ha : R.label a=v)
    (table : List Nat)
    (ht : ∀d : Dart es.length,table.getD (finProdFinEquiv d).val 0=(finProdFinEquiv (R.rotation d)).val)
    (d : Dart (appendEdges N es v.val).length) :
    (attachTable es.length (finProdFinEquiv a).val table).getD (finProdFinEquiv d).val 0=
      (finProdFinEquiv ((appendRibbonAt N es h R v a ha).rotation d)).val := by
  have hb : (finProdFinEquiv d).val < (attachTable es.length (finProdFinEquiv a).val table).length := by
    rw [attachTable_length]
    have hh := (finProdFinEquiv d).isLt
    have he := append_length N es v.val
    omega
  rw [List.getD_eq_getElem _ _ hb]
  simp only [attachTable,List.getElem_map,List.getElem_range]
  have hs := standard_rotation_lookup R a table ht (appendDarts N es v.val d)
  rw [appendDarts_code] at hs
  have hc := congrArg (fun d => (finProdFinEquiv d).val) (append_rotation_commutes N es h R v a ha d)
  rw [appendDarts_code] at hc
  exact hs.trans hc.symm

#print axioms append_table_lookup
#print axioms standard_rotation_lookup
end SourceCountingReduction.CubicRegularizerRibbon
