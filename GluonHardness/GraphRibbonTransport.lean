import GluonHardness.SubdivisionGraphRibbon

/-! Transport a ribbon along explicit vertex and dart enumerations. The dart
map must preserve the actual edge involution and both target endpoints are
proved, so this helper does not infer a graph isomorphism from equal counts. -/
noncomputable section
namespace VariableSubdivision.GraphRibbonTransport
open SubdivisionInterpolation Color.MedialNetwork Color.RibbonEuler CoalitionRibbonSplice

def rotation {e f : Nat} (σ : Equiv.Perm (Dart e)) (darts : Dart f ≃ Dart e) :
    Equiv.Perm (Dart f) := (darts.trans σ).trans darts.symm

theorem rotation_commutes {e f : Nat} (σ : Equiv.Perm (Dart e))
    (darts : Dart f ≃ Dart e) (d : Dart f) :
    darts (rotation σ darts d)=σ (darts d) := by simp [rotation]

theorem boundary_commutes {e f : Nat} (σ : Equiv.Perm (Dart e))
    (darts : Dart f ≃ Dart e)
    (hflip : ∀d,darts (edgeSwitch (fun _=>true) d)=edgeSwitch (fun _=>true) (darts d))
    (d : Dart f) :
    darts (boundaryPermutation (rotation σ darts) (selected Finset.univ) d)=
      boundaryPermutation σ (selected Finset.univ) (darts d) := by
  have hinv (x : Dart f) : darts ((rotation σ darts).symm x)=σ.symm (darts x) := by
    apply σ.injective
    rw [←rotation_commutes σ darts,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change darts ((rotation σ darts).symm (edgeSwitch (selected Finset.univ) d))=
    σ.symm (edgeSwitch (selected Finset.univ) (darts d))
  rw [hinv,edgeSwitch_full,edgeSwitch_full,hflip]

def transport {v e w f : Nat} {g : EdgeList v e} {h : EdgeList w f}
    (R : GraphRibbon g) (vertices : Fin v ≃ Fin w) (darts : Dart f ≃ Dart e)
    (hflip : ∀d,darts (edgeSwitch (fun _=>true) d)=edgeSwitch (fun _=>true) (darts d))
    (hleft : ∀i,vertices (R.label (darts (i,0)))=h.left i)
    (hright : ∀i,vertices (R.label (darts (i,1)))=h.right i) : GraphRibbon h where
  rotation := rotation R.rotation darts
  label d := vertices (R.label (darts d))
  surjective := vertices.surjective.comp (R.surjective.comp darts.surjective)
  sameCycle d k := by
    rw [sameCycle_transport darts (rotation R.rotation darts) R.rotation
      (rotation_commutes R.rotation darts),R.sameCycle]
    exact vertices.injective.eq_iff.symm
  left := hleft
  right := hright
  euler := by
    have hv := Fintype.card_congr (cycleTransport darts (rotation R.rotation darts)
      R.rotation (rotation_commutes R.rotation darts))
    have hf := Fintype.card_congr (cycleTransport darts
      (boundaryPermutation (rotation R.rotation darts) (selected Finset.univ))
      (boundaryPermutation R.rotation (selected Finset.univ)) (boundary_commutes R.rotation darts hflip))
    have hc := Fintype.card_congr (((standardComponents (rotation R.rotation darts)).symm.trans
      (pairTransport darts (rotation R.rotation darts) (edgeSwitch (fun _=>true))
        R.rotation (edgeSwitch (fun _=>true)) (rotation_commutes R.rotation darts) hflip)).trans
      (standardComponents R.rotation))
    have he : f=e := by
      have hh := Fintype.card_congr darts
      simp only [Dart,Fintype.card_prod,Fintype.card_fin] at hh
      omega
    change vertexCycleCount (rotation R.rotation darts)=vertexCycleCount R.rotation at hv
    change boundaryCycleCount (rotation R.rotation darts) (selected Finset.univ)=
      boundaryCycleCount R.rotation (selected Finset.univ) at hf
    change componentCount (rotation R.rotation darts) Finset.univ=
      componentCount R.rotation Finset.univ at hc
    rw [hv,hf,hc,he]
    exact R.euler

/-- The new edge index is mapped to its old index, with an explicit optional
reversal of the two endpoint darts. -/
def edgeDarts {e f : Nat} (edges : Fin f ≃ Fin e) (reverse : Fin f → Bool) : Dart f ≃ Dart e :=
  (Equiv.prodCongrRight (fun i=>if reverse i then Equiv.swap 0 1 else Equiv.refl (Fin 2))).trans
    (Equiv.prodCongr edges (Equiv.refl _))

theorem edgeDarts_apply {e f : Nat} (edges : Fin f ≃ Fin e) (reverse : Fin f → Bool)
    (i : Fin f) (s : Fin 2) : edgeDarts edges reverse (i,s)=
      (edges i,if reverse i then (Equiv.swap 0 1) s else s) := by
  cases h : reverse i <;> simp [edgeDarts,h]

theorem edgeDarts_flip {e f : Nat} (edges : Fin f ≃ Fin e) (reverse : Fin f → Bool)
    (d : Dart f) :
    edgeDarts edges reverse (edgeSwitch (fun _=>true) d)=
      edgeSwitch (fun _=>true) (edgeDarts edges reverse d) := by
  rcases d with ⟨i,s⟩
  cases h : reverse i <;> fin_cases s <;> simp [edgeDarts_apply,edgeSwitch,h]

def transportEdges {v e w f : Nat} {g : EdgeList v e} {h : EdgeList w f}
    (R : GraphRibbon g) (vertices : Fin v ≃ Fin w) (edges : Fin f ≃ Fin e)
    (reverse : Fin f → Bool)
    (hleft : ∀i,vertices (if reverse i then g.right (edges i) else g.left (edges i))=h.left i)
    (hright : ∀i,vertices (if reverse i then g.left (edges i) else g.right (edges i))=h.right i) :
    GraphRibbon h :=
  transport R vertices (edgeDarts edges reverse) (edgeDarts_flip edges reverse)
    (fun i=>by
      rw [edgeDarts_apply]
      cases hi : reverse i <;> simpa [hi,R.left,R.right] using hleft i)
    (fun i=>by
      rw [edgeDarts_apply]
      cases hi : reverse i <;> simpa [hi,R.left,R.right] using hright i)

#print axioms transport
#print axioms transportEdges
end VariableSubdivision.GraphRibbonTransport
