import GluonHardness.CountingColorMixerStripCountingPower
import GluonHardness.CountingColorMixerStripGraph

/-! The recursively counted strip score is exactly the weighted score of the
numbered planar graph, using its frozen vertex/dart enumeration and classes. -/
noncomputable section
namespace CountingColorMixerStripCounting
open CountingColorMixerStrip CountingColorMixerStripGraph
open Color.MedialNetwork CoalitionRibbonSplice CombinatorialMap.EdgeInsertion
open SubdivisionInterpolation
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

def rawEnergy (n : Nat) (c : RawVertex n→Fin 64) (C : Int) : Int :=
  ∑d : RawDart n,if c (label n d)=c (label n (flip n d)) then
    CountingColorMixerGraph.weights C (rawClass n d) else 0

theorem rawEnergy_zero (c : RawVertex 0→Fin 64) (C : Int) : rawEnergy 0 c C=2*C*blockScore c := by
  have hi (a b : Fin 64) (w : Int) : (if a=b then w else 0)=w*CountingColorMixerLocal.eqWeight a b := by
    unfold CountingColorMixerLocal.eqWeight
    split_ifs <;> simp
  have hf0 (e : Fin 16) : edgeSwitch (fun _=>true) (e,0)=(e,1) := rfl
  have hf1 (e : Fin 16) : edgeSwitch (fun _=>true) (e,1)=(e,0) := rfl
  have heq (a b : Fin 64) : CountingColorMixerLocal.eqWeight a b=CountingColorMixerLocal.eqWeight b a := by
    simp [CountingColorMixerLocal.eqWeight,eq_comm]
  simp only [rawEnergy,RawDart,Fintype.sum_prod_type,Fin.sum_univ_two,
    rawClass,label,CountingColorMixerStrip.flip,Tile.label,Tile.flip,CountingColorMixerBlock.vertexLabel,
    CountingColorMixerBlock.classes,CountingColorMixerGraph.weights]
  simp only [hf0,hf1,Fin.sum_univ_succ,hi]
  simp [blockScore,CountingColorMixerLocal.score,CountingColorMixerLocal.next,Fin.sum_univ_succ,heq,finProdFinEquiv]
  ring

theorem rawEnergy_succ (n : Nat) (c : RawVertex (n+1)→Fin 64) (C : Int) :
    rawEnergy (n+1) c C=rawEnergy n (fun v=>c (.inl v)) C+rawEnergy 0 (blockColors n c) C := by
  change (∑d : RawDart n⊕Tile.D,_)=_
  rw [Fintype.sum_sum_type]
  rfl

theorem rawEnergy_score (n : Nat) (c : RawVertex n→Fin 64) (C : Int) :
    rawEnergy n c C=2*C*rawScore n c := by
  induction n with
  | zero => exact rawEnergy_zero c C
  | succ n ih => rw [rawEnergy_succ,ih,rawEnergy_zero,rawScore]; ring

theorem rawClass_flip (n : Nat) (d : RawDart n) : rawClass n (flip n d)=rawClass n d := by
  induction n with
  | zero => rfl
  | succ n ih => cases d with
    | inl d => exact ih d
    | inr d => rfl

theorem inverse_flip (n : Nat) (d : Dart (edgeCount n)) :
    flip n ((CountingColorMixerStripGraph.dartEnumeration n).symm d)=
      (CountingColorMixerStripGraph.dartEnumeration n).symm (edgeSwitch (fun _=>true) d) := by
  apply (CountingColorMixerStripGraph.dartEnumeration n).injective
  simp only [enumeration_flip,Equiv.apply_symm_apply]

theorem rawClass_side (n : Nat) (e : Fin (edgeCount n)) (s : Fin 2) :
    rawClass n ((CountingColorMixerStripGraph.dartEnumeration n).symm (e,s))=classes n e := by
  fin_cases s
  · rfl
  · change rawClass n ((CountingColorMixerStripGraph.dartEnumeration n).symm (edgeSwitch (fun _=>true) (e,0)))=_
    rw [←inverse_flip,rawClass_flip]
    rfl

theorem rawEnergy_numbered (n : Nat) (c : VertexColors (vertexCount n)) (C : Int) :
    rawEnergy n (fun v=>c (vertexEnumeration n v)) C=
      2*ClassedWeightEvaluation.weightedScore (graph n) (classes n) (CountingColorMixerGraph.weights C) c := by
  unfold rawEnergy
  rw [←(CountingColorMixerStripGraph.dartEnumeration n).symm.sum_comp]
  simp only [inverse_flip]
  rw [Fintype.sum_prod_type]
  simp only [rawClass_side,Fin.sum_univ_two]
  unfold ClassedWeightEvaluation.weightedScore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  change (if c (vertexLabel n (e,0))=c (vertexLabel n (e,1)) then _ else 0)+
    (if c (vertexLabel n (e,1))=c (vertexLabel n (e,0)) then _ else 0)=_
  simp only [graph]
  by_cases he : c (vertexLabel n (e,0))=c (vertexLabel n (e,1)) <;> simp [he,eq_comm] <;> ring

theorem graph_score (n : Nat) (c : VertexColors (vertexCount n)) (C : Int) :
    ClassedWeightEvaluation.weightedScore (graph n) (classes n) (CountingColorMixerGraph.weights C) c=
      C*rawScore n (fun v=>c (vertexEnumeration n v)) := by
  have hh := rawEnergy_numbered n c C
  rw [rawEnergy_score] at hh
  nlinarith [hh]

def pullColors (n : Nat) (c : VertexColors (vertexCount n)) : RawVertex n→Fin 64 :=
  fun v=>c (vertexEnumeration n v)
def pushColors (n : Nat) (c : RawVertex n→Fin 64) : VertexColors (vertexCount n) :=
  fun v=>c ((vertexEnumeration n).symm v)

theorem pull_push (n : Nat) (c : RawVertex n→Fin 64) : pullColors n (pushColors n c)=c := by
  funext v
  simp [pullColors,pushColors]
theorem push_pull (n : Nat) (c : VertexColors (vertexCount n)) : pushColors n (pullColors n c)=c := by
  funext v
  simp [pullColors,pushColors]

theorem numbered_max_iff (n : Nat) (c : VertexColors (vertexCount n)) (C : Int) (hC : 0<C) :
    ClassedWeightEvaluation.weightedScore (graph n) (classes n) (CountingColorMixerGraph.weights C) c=
      C*(4*((n : Int)+1)) ↔ rawScore n (pullColors n c)=4*((n : Int)+1) := by
  rw [graph_score]
  constructor
  · exact mul_left_cancel₀ (ne_of_gt hC)
  · intro h; exact congrArg (fun z=>C*z) h

abbrev NumberedFiber (n : Nat) (l r : Pair 64) :=
  {c : VertexColors (vertexCount n) // inputPair n (pullColors n c)=l ∧ outputPair n (pullColors n c)=r ∧
    ClassedWeightEvaluation.weightedScore (graph n) (classes n) (CountingColorMixerGraph.weights 1) c=4*((n : Int)+1)}

def numberingEquiv (n : Nat) (l r : Pair 64) : Fiber n l r≃NumberedFiber n l r where
  toFun x := ⟨pushColors n x.1,by
    refine ⟨?_,?_,?_⟩
    · rw [pull_push]; exact x.2.1
    · rw [pull_push]; exact x.2.2.1
    · rw [graph_score,one_mul]
      change rawScore n (pullColors n (pushColors n x.1))=_
      rw [pull_push]
      exact x.2.2.2⟩
  invFun x := ⟨pullColors n x.1,by
    refine ⟨x.2.1,x.2.2.1,?_⟩
    have h := x.2.2.2
    rw [graph_score,one_mul] at h
    exact h⟩
  left_inv := by intro x; apply Subtype.ext; exact pull_push n x.1
  right_inv := by intro x; apply Subtype.ext; exact push_pull n x.1

def numberedCount (n : Nat) (l r : Pair 64) : Nat := Fintype.card (NumberedFiber n l r)

theorem numberedCount_eq (n : Nat) (l r : Pair 64) : numberedCount n l r=count n l r :=
  Fintype.card_congr (numberingEquiv n l r).symm

theorem numberedCount_fullPower (n : Nat) (l r : Pair 64) :
    (numberedCount n l r : Rat)=CountingColorMixerTransfer.fullPower (n+1)
      (fun p=>if p=r then 1 else 0) l := by
  rw [numberedCount_eq,count_eq_fullPower]

theorem numberedCount_even (r : Nat) (hr : 1≤r) (l p : Pair 64) :
    (numberedCount (2*r-1) l p : Rat)=
      (63 : Rat)^(4*r)*((63 : Rat)^(2*r)*CountingColorMixerTransfer.project (fun x=>if x=p then 1 else 0) l+
        CountingColorMixerTransfer.residual (fun x=>if x=p then 1 else 0) l) := by
  rw [numberedCount_eq]
  exact count_even_64 r hr l p

#print axioms graph_score
#print axioms numberedCount_fullPower
#print axioms numberedCount_even
end CountingColorMixerStripCounting
