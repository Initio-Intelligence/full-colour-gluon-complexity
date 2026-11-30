import GluonHardness.CountingGlobalGraphScore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact target-score separation on the actual numbered global graph.
The strict C>N hypothesis prevents local defects from being hidden by bonus. -/
noncomputable section
namespace CountingGlobalGraphSeparation
open CountingGlobalGraphScore CountingGlobalGraphCore
open Color.MedialNetwork SubdivisionInterpolation CoalitionLocalGadget
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem bounded_target_iff {I : Type*} [Fintype I] (f b : I → Int)
    (hf : ∀i,f i≤b i) (N : Nat) (bonus C : Int) (hbonus : bonus≤N)
    (hC : (N : Int)<C) (k : Nat) :
    C*(∑i,f i)+bonus=C*(∑i,b i)+k ↔ (∀i,f i=b i) ∧ bonus=k := by
  have hb : (∑i,f i)≤∑i,b i := Finset.sum_le_sum (fun i _=>hf i)
  have hpos : 0<C := lt_of_le_of_lt (by positivity) hC
  constructor
  · intro h
    have he : (∑i,f i)=∑i,b i := by
      by_contra hn
      have hlt : (∑i,f i)≤(∑i,b i)-1 := by omega
      have hm := mul_le_mul_of_nonneg_left hlt (le_of_lt hpos)
      have hk : (0 : Int)≤k := by positivity
      nlinarith
    have hall := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i∈Finset.univ)=>hf i)).mp he
    exact ⟨fun i=>hall i (Finset.mem_univ i),by rw [he] at h; omega⟩
  · rintro ⟨he,hbonus⟩
    simp only [he,hbonus]

def baseline (N M r : Nat) : Int := 12*(N : Int)+16*(M : Int)+(2*(M : Int))*(8*(r : Int))

theorem target_iff (ι : (Fin M × Fin 2) ≃ (Fin N × Fin 3)) (r : Nat) (hr : 0<r)
    (c : VertexColors (vertexCount N M r)) (C : Int) (hC : (N : Int)<C) (k : Nat) :
    ClassedWeightEvaluation.weightedScore (graph ι r hr) (classes r) (CountingWheelGraph.weights C) c=
      C*baseline N M r+k ↔
      (∀v,CountingWheelLocal.score (wheels (pull c) v)=12) ∧
      (∀e,edgeScore (chains (pull c) e)=16) ∧
      (∀d : Fin M × Fin 2,ClassedWeightEvaluation.weightedScore
        (CountingColorMixerStripGraph.graph (2*r-1)) (CountingColorMixerStripGraph.classes (2*r-1))
        (CountingColorMixerGraph.weights 1) (strips ι r hr (pull c) d)=4*(((2*r-1 : Nat) : Int)+1)) ∧
      globalBonus (wheels (pull c))=k := by
  let f : Fin N ⊕ (Fin M ⊕ (Fin M × Fin 2)) → Int := Sum.elim
    (fun v=>CountingWheelLocal.score (wheels (pull c) v))
    (Sum.elim (fun e=>edgeScore (chains (pull c) e))
      (fun d=>CountingColorMixerStripCounting.rawScore (2*r-1)
        (fun v=>strips ι r hr (pull c) d (CountingColorMixerStripGraph.vertexEnumeration (2*r-1) v))))
  let b : Fin N ⊕ (Fin M ⊕ (Fin M × Fin 2)) → Int :=
    Sum.elim (fun _=>12) (Sum.elim (fun _=>16) (fun _=>4*(((2*r-1 : Nat) : Int)+1)))
  have hf : ∀i,f i≤b i := by
    rintro (v|e|d)
    · exact CountingWheelLocal.score_bound _
    · exact edge_bound _
    · exact CountingColorMixerStripCounting.rawScore_bound _ _
  have hn : (((2*r-1 : Nat) : Int)+1)=2*(r : Int) := by omega
  have hbase : (∑i,b i)=baseline N M r := by
    simp only [b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,hn,baseline]
    ring
  have h := bounded_target_iff f b hf N (globalBonus (wheels (pull c))) C
    (globalBonus_bound _) hC k
  rw [hbase] at h
  rw [graph_score]
  simp_rw [CountingColorMixerStripCounting.graph_score,one_mul]
  dsimp only [f,b] at h
  simpa only [Fintype.sum_sum_type,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    and_assoc,add_assoc] using h

#print axioms bounded_target_iff
#print axioms target_iff
end CountingGlobalGraphSeparation
