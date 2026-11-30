import GluonHardness.CoalitionRibbonEuler

/-! Identification of the ribbon rotation with the literal compiled graph. -/
noncomputable section
namespace CoalitionRibbonSplice
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion
open CoalitionGraphCompiler

def compiledEdge {N M : Nat} (ι : Incidence N M) (C : Int) :
    ((Fin N × Fin 13) ⊕ (Fin M × Fin 37)) → WeightedEdge (Vertex N M)
  | .inl (v,e) => mapEdge (wheelNode v) 1 ((wheelEdges C).getD e.val (0,0,0))
  | .inr (v,e) => mapEdge (CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι)
      (leftPort ι) (rightPort ι) v) C (chainEdges.getD e.val (0,0,0))

def indexedEdge {N M : Nat} (ι : Incidence N M) (C : Int) (e : Fin (N*13+M*37)) :
    WeightedEdge (Vertex N M) := compiledEdge ι C ((edgeEnumeration N M).symm e)

theorem wheel_ofFn (C : Int) : List.ofFn (fun e : Fin 13 => (wheelEdges C).getD e.val (0,0,0))=
    wheelEdges C := by simp [wheelEdges,List.ofFn_succ]

theorem chain_ofFn : List.ofFn (fun e : Fin 37 => chainEdges.getD e.val (0,0,0))=chainEdges := by
  decide +kernel

theorem ofFn_product {α : Type*} (a b : Nat) (F : Fin a × Fin b → α) :
    List.ofFn (fun i => F (finProdFinEquiv.symm i))=
      (List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin b => F (i,j)))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg F
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change i.val*b+j.val=j.val+b*i.val
  ac_rfl

theorem ofFn_sum {α : Type*} (a b : Nat) (F : Fin a ⊕ Fin b → α) :
    List.ofFn (fun i => F (finSumFinEquiv.symm i))=
      List.ofFn (fun i : Fin a => F (.inl i))++List.ofFn (fun i : Fin b => F (.inr i)) := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    change F (finSumFinEquiv.symm (Fin.castAdd b i))=_
    rw [finSumFinEquiv_symm_apply_castAdd]
  · apply congrArg List.ofFn
    funext i
    rw [finSumFinEquiv_symm_apply_natAdd]

theorem indexedEdge_list {N M : Nat} (ι : Incidence N M) (C : Int) :
    List.ofFn (indexedEdge ι C)=CoalitionOrientedGraphCompiler.compile
      (left ι) (right ι) (leftPort ι) (rightPort ι) C := by
  change List.ofFn (fun e => compiledEdge ι C
    ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm) (finSumFinEquiv.symm e)))=_
  rw [ofFn_sum (N*13) (M*37) (fun e => compiledEdge ι C
    ((Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm) e))]
  change List.ofFn (fun e => compiledEdge ι C (.inl (finProdFinEquiv.symm e)))++
    List.ofFn (fun e => compiledEdge ι C (.inr (finProdFinEquiv.symm e)))=_
  rw [ofFn_product N 13 (fun e => compiledEdge ι C (.inl e)),
    ofFn_product M 37 (fun e => compiledEdge ι C (.inr e))]
  simp only [compiledEdge,CoalitionOrientedGraphCompiler.compile]
  congr 1

theorem vertex_sameCycle_iff {N M : Nat} (ι : Incidence N M)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) (d e : ExpandedDart N M) :
    (rotation ι).SameCycle d e ↔ vertexOf ι d=vertexOf ι e := by
  have hc : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (rotation ι)))=
      Fintype.card (Vertex N M) := by
    change orbitCount (rotation ι)=Fintype.card ((Fin N × Fin 7) ⊕ (Fin M × Fin 10))
    rw [vertex_count_exact ι hsource]
    simp [Nat.mul_comm]
  have hb := (Fintype.bijective_iff_surjective_and_card (vertexQuotientMap ι)).mpr
    ⟨vertexQuotientMap_surjective ι,hc⟩
  constructor
  · intro h
    exact congrArg (vertexQuotientMap ι) (Quotient.sound h)
  · intro h
    exact Quotient.exact (hb.injective h)

def rawEndpoint {N M : Nat} : ((Fin N × Fin 13) ⊕ (Fin M × Fin 37)) → Fin 2 → ExpandedDart N M
  | .inl (v,e),s => .inl (v,finProdFinEquiv (e,s))
  | .inr (v,e),s => .inr (v,finProdFinEquiv (e,s))

theorem dartEnumeration_raw {N M : Nat}
    (e : (Fin N × Fin 13) ⊕ (Fin M × Fin 37)) (s : Fin 2) :
    dartEnumeration N M (rawEndpoint e s)=(edgeEnumeration N M e,s) := by
  rcases e with ⟨v,e⟩ | ⟨v,e⟩ <;> simp [dartEnumeration,rawEndpoint,localSplit]

theorem rawEndpoint_incidence {N M : Nat} (ι : Incidence N M) (C : Int)
    (e : (Fin N × Fin 13) ⊕ (Fin M × Fin 37)) :
    (vertexOf ι (rawEndpoint e 0),vertexOf ι (rawEndpoint e 1))=
      ((compiledEdge ι C e).1,(compiledEdge ι C e).2.1) := by
  rcases e with ⟨v,e⟩ | ⟨v,e⟩
  · fin_cases e <;> rfl
  · fin_cases e <;> rfl

def standardVertex {N M : Nat} (ι : Incidence N M) (d : Dart (N*13+M*37)) : Vertex N M :=
  vertexOf ι ((dartEnumeration N M).symm d)

theorem indexedEdge_incidence {N M : Nat} (ι : Incidence N M) (C : Int) (e : Fin (N*13+M*37)) :
    (standardVertex ι (e,0),standardVertex ι (e,1))=
      ((indexedEdge ι C e).1,(indexedEdge ι C e).2.1) := by
  obtain ⟨e,rfl⟩ := (edgeEnumeration N M).surjective e
  unfold standardVertex indexedEdge
  rw [← dartEnumeration_raw e 0,← dartEnumeration_raw e 1]
  simp only [Equiv.symm_apply_apply]
  exact rawEndpoint_incidence ι C e

theorem standardVertex_surjective {N M : Nat} (ι : Incidence N M) :
    Function.Surjective (standardVertex ι) :=
  (vertexOf_surjective ι).comp (dartEnumeration N M).symm.surjective

theorem standardVertex_sameCycle_iff {N M : Nat} (ι : Incidence N M)
    (hsource : (vertexCycleCount (sourceRotation ι) : Int)-M+
      boundaryCycleCount (sourceRotation ι) (selected Finset.univ)=
      2*componentCount (sourceRotation ι) Finset.univ) (d e : Dart (N*13+M*37)) :
    (standardRotation ι).SameCycle d e ↔ standardVertex ι d=standardVertex ι e := by
  obtain ⟨d,rfl⟩ := (dartEnumeration N M).surjective d
  obtain ⟨e,rfl⟩ := (dartEnumeration N M).surjective e
  rw [← sameCycle_transport (dartEnumeration N M) (rotation ι) (standardRotation ι)
    (dartEnumeration_rotation ι),vertex_sameCycle_iff ι hsource]
  simp only [standardVertex,Equiv.symm_apply_apply]

#print axioms indexedEdge_list
#print axioms vertex_sameCycle_iff
#print axioms indexedEdge_incidence
#print axioms standardVertex_sameCycle_iff
end CoalitionRibbonSplice
