import GluonHardness.EncodedMedialTableSemantics
import GluonHardness.GraphRibbonPrimal
import GluonHardness.EncodedSubdivisionEnumeration

noncomputable section
namespace Color.BipartiteMedialQueries
open BipartiteGadget ChainGadget MedialNetwork VariableSubdivision SubdivisionInterpolation
open EncodedMedialTableSemantics

def side {m} (flip : Fin m → Bool) (p : Fin m×Fin 4) := xor (flip p.1) (boundarySide p.2)

def Consistent {m e} (W : ClosedFourWiring m e) (flip : Fin m → Bool) :=
  ∀ j,side flip (W.symm (j,0))≠side flip (W.symm (j,1))

theorem chain {m e} (W : ClosedFourWiring m e) (flip : Fin m → Bool) (hf : Consistent W flip) (n : ℕ) :
    Consistent (chainWiring W n) (fun k => flip (finProdFinEquiv.symm k).1) := by
  intro j; obtain ⟨p,rfl⟩ := (chainEdgeEquiv n).surjective j
  cases p with
  | inl ij =>
    obtain ⟨i,j,a⟩ := ij
    unfold side; simp only [EncodedChainTableSemantics.internal_endpoint,Equiv.symm_apply_apply]
    have h := chain_internal_opposite n (j,a)
    change boundarySide (chainPortInv n _).2≠boundarySide (chainPortInv n _).2 at h
    cases flip i <;> simpa using h
  | inr j =>
    unfold side; simp only [EncodedChainTableSemantics.external_endpoint,Equiv.symm_apply_apply]
    have he (p : Fin 4) : boundarySide (chainPortInv n (Sum.inr p)).2=boundarySide p := chain_boundary_side n p
    simp only [he]; exact hf j

theorem expanded {m e} (W : ClosedFourWiring m e) (flip : Fin m → Bool) (hf : Consistent W flip) :
    IsBipartite (expandedCubicGraph W) := by
  let χ (v : Fin (m*6)) := xor (flip (finProdFinEquiv.symm v).1) (expandedVertexSide v)
  refine ⟨χ,?_⟩
  intro j; obtain ⟨p,rfl⟩ := expandedEdgeEquiv.surjective j
  cases p with
  | inl ij =>
    obtain ⟨i,j⟩ := ij; dsimp only [χ]
    rw [cubic_endpoint_side,cubic_endpoint_side]
    simp only [EncodedGadgetTableSemantics.internal_endpoint,Equiv.symm_apply_apply]
    cases flip i <;> simpa using ladder_internal_opposite j
  | inr j =>
    dsimp only [χ]; rw [cubic_endpoint_side,cubic_endpoint_side]
    simp only [EncodedGadgetTableSemantics.external_endpoint,Equiv.symm_apply_apply]
    exact hf j

theorem colors {m e} (W : ClosedFourWiring m e) (flip : Fin m → Bool) (hf : Consistent W flip) (n : ℕ) :
    IsBipartite (EdgeColoredGadget.colorOrderedQueryGraph W n) := by
  obtain ⟨χ,hχ⟩ := expanded _ _ (chain W flip hf n)
  exact ⟨χ,fun j => hχ j⟩

theorem medial {v e} {g : EdgeList v e} (R : GraphRibbon g) (χ : Fin v → Bool)
    (hc : ∀ i,χ (g.left i)≠χ (g.right i)) :
    Consistent (medialWiring R.rotation) (fun i => χ (g.left i)) := by
  let flip := fun i => χ (g.left i)
  have localColor (d : Dart e) (s : Fin 2) :
      side flip ((portSplit e).symm (d,s))=xor (χ (R.label d)) (decide (s=1)) := by
    obtain ⟨i,k⟩ := d
    have hh := hc i
    fin_cases k <;> fin_cases s <;>
      simp [side,flip,portSplit,localPort,boundarySide,R.left,R.right] <;>
      cases h : χ (g.left i) <;> cases h' : χ (g.right i) <;> simp_all
  intro j
  obtain ⟨d,rfl⟩ := finProdFinEquiv.surjective j
  simp only [medial_endpoint,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,localColor]
  have he := (R.sameCycle d (R.rotation d)).mp (by exact ⟨1,by simp⟩)
  change side flip ((portSplit e).symm (d,0))≠side flip ((portSplit e).symm (R.rotation d,1))
  rw [localColor,localColor,he]; cases χ (R.label (R.rotation d)) <;> decide

def partition {v e} (n : Fin e → ℕ) : Vertices v n → Bool
  | .inl _ => false
  | .inr ⟨_,j⟩ => decide ((j.val+1)%2=1)

theorem position_side {v e} (g : EdgeList v e) (n : Fin e → ℕ) (hn : ∀ i,n i%2=1)
    (i : Fin e) (j : Fin (n i+2)) : partition n (position g n i j)=decide (j.val%2=1) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [partition]
  · refine Fin.lastCases ?_ (fun a => ?_) k
    · rw [show (Fin.last (n i)).succ=Fin.last (n i+1) from rfl,position_last]
      have := hn i; simp [partition,show (n i+1)%2≠1 by omega]
    · rw [position_internal]; rfl

theorem subdivision {v e} (g : EdgeList v e) (n : Fin e → ℕ) (hn : ∀ i,n i%2=1) :
    let G := EncodedSubdivisionEnumeration.explicitGraph g n
    ∃ χ : Fin (v+∑ i,n i) → Bool,∀ i,χ (G.left i)≠χ (G.right i) := by
  refine ⟨fun k => partition n ((EncodedSubdivisionEnumeration.vertexEquiv n).symm k),?_⟩
  intro i
  simp only [EncodedSubdivisionEnumeration.explicitGraph,Equiv.symm_apply_apply,left,right,position_side g n hn]
  change decide (_%2=1)≠decide ((_+1)%2=1); grind

end Color.BipartiteMedialQueries
