import GluonHardness.EncodedCoalitionInputSemantics

namespace SourceCountingReduction.EncodedCoalitionRotationSemantics
open CoalitionRibbonSplice Color.MedialNetwork EncodedCoalitionInputSemantics
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def expandedCode {N M : Nat} : ExpandedDart N M → Nat
  | .inl (v,i) => v.val*26+i.val
  | .inr (e,i) => N*26+e.val*74+i.val

theorem wheelCode_eq (p : Fin 3) : EncodedCoalition.wheelCode p.val=(wheelCode p).val := by
  fin_cases p <;> rfl
 theorem frontCode_eq (s : Fin 2) : EncodedCoalition.frontCode s.val=(frontCode s).val := by
  fin_cases s <;> rfl
 theorem backCode_eq (s : Fin 2) : EncodedCoalition.backCode s.val=(backCode s).val := by
  fin_cases s <;> rfl
 theorem portNext_val (p : Fin 3) : (portNext p).val=(p.val+1)%3 := by fin_cases p <;> rfl
 theorem portPrev_val (p : Fin 3) : (portNext.symm p).val=(p.val+2)%3 := by fin_cases p <;> rfl

theorem spliceWheel_eq {N M : Nat} (ι : Incidence N M) (v : Fin N) (p : Fin 3) :
    EncodedCoalition.spliceWheel (input ι) v.val p.val=
      expandedCode (N:=N) (back (ι.symm ((shift N).symm (v,p)))) := by
  unfold EncodedCoalition.spliceWheel
  rw [←portPrev_val, input_idxOf ι (v,portNext.symm p)]
  dsimp only
  have hs := (ι.symm (v,portNext.symm p)).2.isLt
  have hd : (2*(ι.symm (v,portNext.symm p)).1.val+(ι.symm (v,portNext.symm p)).2.val)/2=
      (ι.symm (v,portNext.symm p)).1.val := by omega
  have hm : (2*(ι.symm (v,portNext.symm p)).1.val+(ι.symm (v,portNext.symm p)).2.val)%2=
      (ι.symm (v,portNext.symm p)).2.val := by omega
  rw [hd,hm,backCode_eq]
  simp [expandedCode,back,shift,input,Nat.mul_comm,Prod.map]

theorem spliceFront_eq {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    EncodedCoalition.spliceFront (input ι) d.1.val d.2.val=expandedCode (M:=M) (wheelCut (ι d)) := by
  unfold EncodedCoalition.spliceFront
  rw [input_get]
  dsimp only
  rw [wheelCode_eq]
  rfl

theorem spliceBack_eq {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    EncodedCoalition.spliceBack (input ι) d.1.val d.2.val=expandedCode (N:=N) (front (sourceRotation ι d)) := by
  unfold EncodedCoalition.spliceBack
  rw [input_get]
  dsimp only
  rw [←portNext_val, input_idxOf ι ((ι d).1,portNext (ι d).2)]
  have hs := (ι.symm ((ι d).1,portNext (ι d).2)).2.isLt
  have hd : (2*(ι.symm ((ι d).1,portNext (ι d).2)).1.val+(ι.symm ((ι d).1,portNext (ι d).2)).2.val)/2=
      (ι.symm ((ι d).1,portNext (ι d).2)).1.val := by omega
  have hm : (2*(ι.symm ((ι d).1,portNext (ι d).2)).1.val+(ι.symm ((ι d).1,portNext (ι d).2)).2.val)%2=
      (ι.symm ((ι d).1,portNext (ι d).2)).2.val := by omega
  rw [hd,hm,frontCode_eq]
  simp [expandedCode,front,sourceRotation,shift,input,Nat.mul_comm,Prod.map]

theorem expandedCode_eq {N M : Nat} (d : ExpandedDart N M) :
    expandedCode d=(finProdFinEquiv (dartEnumeration N M d)).val := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩ <;>
    simp [expandedCode,dartEnumeration,localSplit,edgeEnumeration,finProdFinEquiv,finSumFinEquiv] <;> omega

theorem splice_eq {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    EncodedCoalition.splice (input ι) (expandedCode d)=expandedCode (splice ι d) := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · have hb : v.val*26+i.val<26*N := by have := v.isLt; have := i.isLt; omega
    have hd : (v.val*26+i.val)/26=v.val := by have := i.isLt; omega
    have hm : (v.val*26+i.val)%26=i.val := by have := i.isLt; omega
    simp only [EncodedCoalition.splice,expandedCode,input,hb,ite_true,hd,hm]
    fin_cases i <;> simp only [splice,wheelRole,ite_true] <;>
      norm_num only [Fin.val_zero,Fin.val_one,Fin.val_natCast,ite_true,ite_false] <;>
      first | rfl | exact spliceWheel_eq ι v 0 | exact spliceWheel_eq ι v 1 | exact spliceWheel_eq ι v 2
  · have hb : ¬N*26+e.val*74+i.val<26*N := by omega
    have hs : N*26+e.val*74+i.val-26*N=e.val*74+i.val := by omega
    have hd : (e.val*74+i.val)/74=e.val := by have := i.isLt; omega
    have hm : (e.val*74+i.val)%74=i.val := by have := i.isLt; omega
    simp only [EncodedCoalition.splice,expandedCode,input,hb,ite_false,hs,hd,hm]
    fin_cases i <;> simp only [splice,chainRole,ite_true] <;>
      norm_num only [Fin.val_zero,Fin.val_one,Fin.val_natCast,ite_true,ite_false] <;>
      first | rfl | exact spliceFront_eq ι (e,0) | exact spliceFront_eq ι (e,1) |
        exact spliceBack_eq ι (e,0) | exact spliceBack_eq ι (e,1)

theorem wheelNext_eq (i : Fin 26) :
    EncodedCoalition.wheelNext.getD i.val 0=(wheelPermutation i).val := by fin_cases i <;> rfl

theorem chainPrev_eq (i : Fin 74) :
    EncodedCoalition.chainPrev.getD i.val 0=(reversedChainPermutation i).val := by fin_cases i <;> rfl

theorem baseRotation_eq {N M : Nat} (d : ExpandedDart N M) :
    EncodedCoalition.baseRotation N (expandedCode d)=expandedCode (baseRotation N M d) := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · have hb : v.val*26+i.val<26*N := by have := v.isLt; have := i.isLt; omega
    have hd : (v.val*26+i.val)/26=v.val := by have := i.isLt; omega
    have hm : (v.val*26+i.val)%26=i.val := by have := i.isLt; omega
    simp only [EncodedCoalition.baseRotation,expandedCode,hb,ite_true,hd,hm,wheelNext_eq]
    rfl
  · have hb : ¬N*26+e.val*74+i.val<26*N := by omega
    have hs : N*26+e.val*74+i.val-26*N=e.val*74+i.val := by omega
    have hd : (e.val*74+i.val)/74=e.val := by have := i.isLt; omega
    have hm : (e.val*74+i.val)%74=i.val := by have := i.isLt; omega
    simp only [EncodedCoalition.baseRotation,expandedCode,hb,ite_false,hs,hd,hm,chainPrev_eq]
    change 26*N+e.val*74+(reversedChainPermutation i).val=N*26+e.val*74+(reversedChainPermutation i).val
    omega

theorem rotation_point {N M : Nat} (ι : Incidence N M) (d : Fin ((N*13+M*37)*2)) :
    EncodedCoalition.baseRotation N (EncodedCoalition.splice (input ι) d.val)=
      (finProdFinEquiv (standardRotation ι (finProdFinEquiv.symm d))).val := by
  obtain ⟨d,rfl⟩ := ((dartEnumeration N M).trans finProdFinEquiv).surjective d
  change EncodedCoalition.baseRotation N
    (EncodedCoalition.splice (input ι) (finProdFinEquiv (dartEnumeration N M d)).val)=_
  rw [←expandedCode_eq,splice_eq,baseRotation_eq,expandedCode_eq]
  simp [standardRotation,rotation,splicePermutation]

theorem rotationTable_eq {N M : Nat} (ι : Incidence N M) :
    EncodedCoalition.rotationTable (input ι)=
      Color.EncodedMedialTableSemantics.rotationTable (standardRotation ι) := by
  apply List.ext_getElem
  · simp only [EncodedCoalition.rotationTable,input,List.length_map,List.length_range,
      Color.EncodedMedialTableSemantics.rotationTable,List.length_ofFn]
    omega
  · intro i hi hj
    have hh : i<(N*13+M*37)*2 := by
      simpa only [Color.EncodedMedialTableSemantics.rotationTable,List.length_ofFn] using hj
    simpa only [EncodedCoalition.rotationTable,input,List.getElem_map,List.getElem_range,
      Color.EncodedMedialTableSemantics.rotationTable,List.getElem_ofFn] using rotation_point ι ⟨i,hh⟩

#print axioms rotation_point
#print axioms rotationTable_eq
#print axioms expandedCode_eq
#print axioms splice_eq
#print axioms baseRotation_eq
#print axioms spliceWheel_eq
#print axioms spliceFront_eq
#print axioms spliceBack_eq
end SourceCountingReduction.EncodedCoalitionRotationSemantics
