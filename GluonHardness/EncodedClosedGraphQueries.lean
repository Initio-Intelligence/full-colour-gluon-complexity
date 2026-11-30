import GluonHardness.PrimalQueryRuntime
import GluonHardness.EncodedPrimalQueriesSemantics
import GluonHardness.SquaredGraphColoringRecovery

namespace SourceCountingReduction.EncodedClosedGraphQueries
open Turing.MultiTapeTM ColoredWordRuntime RationalInterpolationRuntime
open Color MedialNetwork EncodedColoredWordSemantics EncodedMedialTableSemantics
abbrev Query := (ℕ×List EncodedColoredWord.Edge)×ℕ
abbrev queryEnc := encPair (encPair encUnary tableEncoding) encUnary
abbrev Source := ℕ×List ℕ
abbrev sourceEnc := encPair encUnary (encList encUnary)
abbrev indexedEnc := encPair sourceEnc encUnary

def budget (sq : Bool) (v : ℕ) := (if sq then 12 else 6)*v+2
def size (sq : Bool) (m : ℕ) := EncodedPrimalQueries.queryCount (if sq then 2*m else m)
def query (sq : Bool) (x : Source) (i : ℕ) : Query :=
  let chains := EncodedChainTable.chain x.1 i (EncodedMedialTable.wires x.1 x.2)
  let m := x.1*(i+1)
  ((m*6,EncodedGadgetTable.expand m chains),budget sq (m*6))
def batch (sq : Bool) (x : Source) := (List.range (size sq x.1)).map (query sq x)

attribute [local fun_prop] GadgetTableRuntime.expand_polytime ChainTableRuntime.chain_polytime
  MedialTableRuntime.wires_polytime PrimalQueryRuntime.queryCount_polytime
attribute [local irreducible] EncodedGadgetTable.expand EncodedChainTable.chain EncodedMedialTable.wires
  EncodedPrimalQueries.queryCount
set_option maxHeartbeats 1200000

@[fun_prop] theorem query_time (sq : Bool) : ComputableInPolyTime (fun z : Source×ℕ => query sq z.1 z.2)
    indexedEnc queryEnc := by cases sq <;> unfold query budget <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte] <;> fun_prop

@[fun_prop] theorem size_time (sq : Bool) : ComputableInPolyTime (size sq) encUnary encUnary := by
  cases sq <;> unfold size <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte] <;> fun_prop

theorem batch_time (sq : Bool) : ComputableInPolyTime (batch sq) sourceEnc (encList queryEnc) := by
  unfold batch; apply ComputableInPolyTime.mapWithInput (encA:=encUnary)
  · fun_prop
  · exact query_time sq

theorem query_eq (sq : Bool) {m} (σ : Equiv.Perm (Dart m)) (i : ℕ) :
    query sq (m,rotationTable σ) i=
      ((m*(i+1)*6,edgeTable (EdgeColoredGadget.colorOrderedQueryGraph (medialWiring σ) i)
          EdgeColoredGadget.expandedEdgeLabel),budget sq (m*(i+1)*6)) := by
  dsimp only [query]
  rw [wires_eq_table,EncodedChainTableSemantics.chain_eq_wireTable,EncodedGadgetTableSemantics.expand_eq_table]; rfl

def exponent (sq : Bool) : ℕ := if sq then 2 else 1

/-- An edge record contains its two vertex numbers and its common port label.
Ordering the ports by label determines every entry of the contraction. -/
noncomputable def Accurate (sq : Bool) (q : Query) (y : Fraction) : Prop :=
  ∀ {v e} (G : ClosedColorGraph.CubicGraph v e) (c : Fin e → Fin 3),
    q.1=(v,edgeTable G c) → (∀ i j,c (G.incidence (i,j)).1=j) →
    BipartiteGadget.IsBipartite G →
    y.2≠0 ∧ |(value y:ℝ)-ClosedColorGraph.fEvaluation G^exponent sq|≤
      |ClosedColorGraph.fEvaluation G^exponent sq| /2^q.2

theorem actual_reply (sq : Bool) {m} (σ : Equiv.Perm (Dart m)) (i : ℕ)
    (hb : BipartiteGadget.IsBipartite (EdgeColoredGadget.colorOrderedQueryGraph (medialWiring σ) i))
    (y : Fraction) (hy : Accurate sq (query sq (m,rotationTable σ) i) y) :
    let G := EdgeColoredGadget.colorOrderedQueryGraph (medialWiring σ) i
    y.2≠0 ∧ |(value y:ℝ)-ClosedColorGraph.fEvaluation G^exponent sq|≤
      |ClosedColorGraph.fEvaluation G^exponent sq| /2^budget sq (m*(i+1)*6) := by
  rw [query_eq] at hy
  exact hy _ _ rfl (EdgeColoredGadget.colorOrderedGraph_port_labels _) hb

end SourceCountingReduction.EncodedClosedGraphQueries
