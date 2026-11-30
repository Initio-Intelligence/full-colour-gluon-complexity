import GluonHardness.CoalitionRibbonComponents

/-! Actual vertex labels and the source cubic vertex quotient. -/
noncomputable section
namespace CoalitionRibbonSplice
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion

theorem vertexOf_surjective {N M : Nat} (ι : Incidence N M) :
    Function.Surjective (vertexOf ι) := by
  intro x
  rcases x with ⟨v,a⟩ | ⟨e,a⟩
  · refine ⟨Sum.inl (v,finProdFinEquiv (CoalitionRibbonTiles.Wheel.vertexRep a)),?_⟩
    change Sum.inl (v,CoalitionRibbonTiles.Wheel.vertexLabel
      (finProdFinEquiv.symm (finProdFinEquiv (CoalitionRibbonTiles.Wheel.vertexRep a))))=_
    rw [Equiv.symm_apply_apply]
    have h : ∀ a,CoalitionRibbonTiles.Wheel.vertexLabel (CoalitionRibbonTiles.Wheel.vertexRep a)=a := by
      decide +kernel
    rw [h]
  · let a' : Fin 14 := ![2,3,4,5,8,9,10,11,12,13] a
    refine ⟨Sum.inr (e,finProdFinEquiv (CoalitionRibbonTiles.Chain.vertexRep a')),?_⟩
    change CoalitionOrientedGraphCompiler.edgeNode (left ι) (right ι) (leftPort ι) (rightPort ι) e
      (CoalitionRibbonTiles.Chain.vertexLabel
        (finProdFinEquiv.symm (finProdFinEquiv (CoalitionRibbonTiles.Chain.vertexRep a'))))=_
    rw [Equiv.symm_apply_apply]
    have h : ∀ a,CoalitionRibbonTiles.Chain.vertexLabel (CoalitionRibbonTiles.Chain.vertexRep a)=a := by
      decide +kernel
    rw [h]
    fin_cases a <;> rfl

theorem vertexOf_power {N M : Nat} (ι : Incidence N M) (k : Nat) (d : ExpandedDart N M) :
    vertexOf ι (((rotation ι)^k) d)=vertexOf ι d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,rotation_incidence,ih]

def vertexQuotientMap {N M : Nat} (ι : Incidence N M) :
    Quotient (Equiv.Perm.SameCycle.setoid (rotation ι)) → CoalitionGraphCompiler.Vertex N M :=
  Quotient.lift (vertexOf ι) (by
    intro x y h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    exact (vertexOf_power ι k x).symm)

theorem vertexQuotientMap_surjective {N M : Nat} (ι : Incidence N M) :
    Function.Surjective (vertexQuotientMap ι) := by
  intro v
  obtain ⟨d,hd⟩ := vertexOf_surjective ι v
  exact ⟨Quotient.mk _ d,hd⟩

theorem vertex_count_lower {N M : Nat} (ι : Incidence N M) :
    7*N+10*M ≤ orbitCount (rotation ι) := by
  have h := Fintype.card_le_of_surjective (vertexQuotientMap ι) (vertexQuotientMap_surjective ι)
  change Fintype.card ((Fin N × Fin 7) ⊕ (Fin M × Fin 10)) ≤ orbitCount (rotation ι) at h
  simpa [Nat.mul_comm] using h

theorem sourceRotation_incidence {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    ι (sourceRotation ι d)=shift N (ι d) := by simp [sourceRotation]

theorem source_vertex_count {N M : Nat} (ι : Incidence N M) :
    orbitCount (sourceRotation ι)=N := by
  apply CoalitionRibbonCertificates.orbit_count (sourceRotation ι) (fun d => (ι d).1)
    (fun v => ι.symm (v,0)) (fun d => (ι d).2.val)
  · intro v; simp
  · intro d; rw [sourceRotation_incidence]; rfl
  · intro d
    apply ι.injective
    rw [commute_power ι (sourceRotation ι) (shift N) (sourceRotation_incidence ι),Equiv.apply_symm_apply]
    rcases hd : ι d with ⟨v,p⟩
    fin_cases p <;> rfl

#print axioms vertex_count_lower
#print axioms source_vertex_count
end CoalitionRibbonSplice
