import GluonHardness.CountingCoalitionChain
import GluonHardness.CountingCoalitionAverage

/-! The averaged kernel is the exact fixed-boundary fourteen-vertex chain
fiber proved separately, rather than a supplied abstract counting function. -/
noncomputable section
namespace CountingCoalitionChainAverage
open CountingCoalitionTransfer

def literalKernel {q : Nat} (l r : Pair q) : Rat :=
  CountingCoalitionChain.edgeCount l.1 l.2 r.1 r.2

theorem literalKernel_eq_edgeKernel {q : Nat} :
    (literalKernel (q := q))=CountingCoalitionAverage.edgeKernel := by
  funext l r
  exact CountingCoalitionChain.edgeCount_rat_eq l.1 l.2 r.1 r.2

theorem both_project_literal_64 (l r : Pair 64) :
    CountingColorMixerTransfer.project
      (fun p=>CountingColorMixerTransfer.project (literalKernel p) r) l=
      CountingCoalitionAverage.logicalKernel (decide (l.1=l.2)) (decide (r.1=r.2)) := by
  rw [literalKernel_eq_edgeKernel]
  exact CountingCoalitionAverage.both_project_64 l r

theorem both_project_literal_values_64 (l r : Pair 64) :
    CountingColorMixerTransfer.project
      (fun p=>CountingColorMixerTransfer.project (literalKernel p) r) l=
      if l.1=l.2 then (if r.1=r.2 then 0 else (1876833 : Rat)/8)
      else if r.1=r.2 then (1876833 : Rat)/8 else 242172 := by
  rw [both_project_literal_64]
  simp [CountingCoalitionAverage.logicalKernel]

theorem both_project_literal_pos_64 (l r : Pair 64) (h : ¬(l.1=l.2 ∧ r.1=r.2)) :
    0<CountingColorMixerTransfer.project
      (fun p=>CountingColorMixerTransfer.project (literalKernel p) r) l := by
  rw [both_project_literal_64]
  apply CountingCoalitionAverage.logicalKernel_pos
  simpa only [decide_eq_true_eq] using h

#print axioms both_project_literal_64
end CountingCoalitionChainAverage
