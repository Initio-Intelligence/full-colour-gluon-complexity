import GluonHardness.CubicGadget
import GluonHardness.GadgetPowers

noncomputable section
namespace Color.ChainGadget
open scoped BigOperators
open Color.GadgetPowers
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- A length-(n+1) chain has n pairs of internal wire colors. -/
noncomputable def pathEvaluation (A : Matrix PairIndex PairIndex ℝ) (n : ℕ)
    (a b : PairIndex) : ℝ :=
  ∑ χ : Fin n → PairIndex, ∏ j : Fin (n+1),
    A (Fin.cons (α := fun _ => PairIndex) a χ j) (Fin.snoc (α := fun _ => PairIndex) χ b j)

theorem sum_path_assignment_succ {n : ℕ} (f : (Fin (n+1) → PairIndex) → ℝ) :
    (∑ χ : Fin (n+1) → PairIndex, f χ) =
      ∑ x : PairIndex, ∑ χ : Fin n → PairIndex, f (Fin.cons x χ) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => PairIndex)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

theorem pathProduct_cons (A : Matrix PairIndex PairIndex ℝ) {n : ℕ}
    (a b x : PairIndex) (χ : Fin n → PairIndex) :
    (∏ j : Fin (n+2), A
      (Fin.cons (α := fun _ => PairIndex) a (Fin.cons x χ) j)
      (Fin.snoc (α := fun _ => PairIndex) (Fin.cons x χ) b j)) =
    A a x * ∏ j : Fin (n+1), A
      (Fin.cons (α := fun _ => PairIndex) x χ j)
      (Fin.snoc (α := fun _ => PairIndex) χ b j) := by
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem pathEvaluation_eq_power (A : Matrix PairIndex PairIndex ℝ) (n : ℕ)
    (a b : PairIndex) : pathEvaluation A n a b = (A^(n+1)) a b := by
  induction n generalizing a with
  | zero => simp [pathEvaluation, Fin.snoc]
  | succ n ih =>
    unfold pathEvaluation
    rw [sum_path_assignment_succ]
    simp_rw [pathProduct_cons]
    simp_rw [← Finset.mul_sum]
    change (∑ x : PairIndex, A a x * pathEvaluation A n x b) = _
    simp_rw [ih]
    calc
      (∑ x, A a x * (A^(n+1)) x b) = (A * A^(n+1)) a b :=
        by rw [Matrix.mul_apply]
      _ = (A^(n+1+1)) a b :=
        congrArg (fun M : Matrix PairIndex PairIndex ℝ => M a b) (pow_succ' A (n+1)).symm

/-- Input ports 0,1 at layer zero and output ports 2,3 at layer n are external. -/
def chainPort (n : ℕ) : (Fin (n+1) × Fin 4) →
    (((Fin n × Fin 2) × Fin 2) ⊕ Fin 4) := fun q =>
  if hp : q.2.val < 2 then
    if hj : q.1.val = 0 then Sum.inr q.2
    else Sum.inl ((⟨q.1.val-1, by omega⟩, ⟨q.2.val, hp⟩), 1)
  else
    if hj : q.1.val = n then Sum.inr q.2
    else Sum.inl ((⟨q.1.val, by omega⟩, ⟨q.2.val-2, by omega⟩), 0)

def chainPortInv (n : ℕ) : (((Fin n × Fin 2) × Fin 2) ⊕ Fin 4) →
    (Fin (n+1) × Fin 4)
  | Sum.inl ((j,leg),side) =>
      if side.val = 0 then (j.castSucc, ⟨leg.val+2, by omega⟩)
      else (j.succ, ⟨leg.val, by omega⟩)
  | Sum.inr p => if p.val < 2 then (0,p) else (Fin.last n,p)

theorem chainPort_left_inv (n : ℕ) : Function.LeftInverse (chainPortInv n) (chainPort n) := by
  rintro ⟨j,p⟩
  have hj := j.isLt
  by_cases hz : j.val = 0 <;> by_cases hn : j.val = n <;>
    fin_cases p <;>
    simp [chainPort, chainPortInv, hz, hn] <;>
    simp_all [Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

theorem chainPort_right_inv (n : ℕ) : Function.RightInverse (chainPortInv n) (chainPort n) := by
  intro q
  rcases q with ⟨⟨j,leg⟩,side⟩ | p
  · have hj := j.isLt
    have hn : j.val ≠ n := by omega
    fin_cases leg <;> fin_cases side <;>
      simp [chainPortInv, chainPort, hn]
  · fin_cases p <;> simp [chainPortInv, chainPort]

def chainIncidence (n : ℕ) : (Fin (n+1) × Fin 4) ≃
    (((Fin n × Fin 2) × Fin 2) ⊕ Fin 4) where
  toFun := chainPort n
  invFun := chainPortInv n
  left_inv := chainPort_left_inv n
  right_inv := chainPort_right_inv n

def pairColor (x : PairIndex) (leg : Fin 2) : ColorIndex := ![x.1,x.2] leg

def chainLocalColors (n : ℕ) (ψ : Fin n → PairIndex) (β : Fin 4 → ColorIndex)
    (j : Fin (n+1)) (p : Fin 4) : ColorIndex :=
  match chainPort n (j,p) with
  | Sum.inl ((t,leg),_) => pairColor (ψ t) leg
  | Sum.inr boundary => β boundary

theorem cons_at (n : ℕ) (a : PairIndex) (ψ : Fin n → PairIndex) (j : Fin (n+1)) :
    Fin.cons (α := fun _ => PairIndex) a ψ j =
      if h : j.val = 0 then a else ψ ⟨j.val-1, by omega⟩ := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp

theorem snoc_at (n : ℕ) (ψ : Fin n → PairIndex) (b : PairIndex) (j : Fin (n+1)) :
    Fin.snoc (α := fun _ => PairIndex) ψ b j =
      if h : j.val = n then b else ψ ⟨j.val, by omega⟩ := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · have hn : i.val ≠ n := by omega
    simp [hn]

theorem chainLocalColors_formula (n : ℕ) (ψ : Fin n → PairIndex)
    (β : Fin 4 → ColorIndex) (j : Fin (n+1)) :
    chainLocalColors n ψ β j =
      ![(Fin.cons (α := fun _ => PairIndex) (β 0,β 1) ψ j).1,
        (Fin.cons (α := fun _ => PairIndex) (β 0,β 1) ψ j).2,
        (Fin.snoc (α := fun _ => PairIndex) ψ (β 2,β 3) j).1,
        (Fin.snoc (α := fun _ => PairIndex) ψ (β 2,β 3) j).2] := by
  funext p
  by_cases hz : j.val = 0 <;> by_cases hn : j.val = n <;>
    fin_cases p <;>
    simp [chainLocalColors, chainPort, pairColor, cons_at, snoc_at, hz, hn] <;>
    simp_all [-Fin.val_eq_zero_iff]

/-- The explicit local chain contracts to the same power used by interpolation. -/
theorem chain_local_evaluation (A : RealTensor4) (n : ℕ) (β : Fin 4 → ColorIndex) :
    (∑ ψ : Fin n → PairIndex, ∏ j : Fin (n+1),
      TensorNetwork.ofCurried A (chainLocalColors n ψ β j)) =
    TensorNetwork.ofCurried (realTensorPower A (n+1)) β := by
  simp_rw [chainLocalColors_formula]
  change pathEvaluation (tensorMatrix A) n (β 0,β 1) (β 2,β 3) = _
  rw [pathEvaluation_eq_power]
  exact congrArg (fun M : Matrix PairIndex PairIndex ℝ => M (β 0,β 1) (β 2,β 3))
    (tensorMatrix_realTensorPower A (n+1)).symm

/-- Incidence of all chains, retaining all original edge endpoints. -/
def chainGlobalPortEquiv {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ((Fin m × Fin (n+1)) × Fin 4) ≃
      (((Fin m × (Fin n × Fin 2)) ⊕ Fin e) × Fin 2) :=
  (Equiv.prodAssoc (Fin m) (Fin (n+1)) (Fin 4)).trans
  ((Equiv.prodCongr (Equiv.refl _) (chainIncidence n)).trans
  ((Equiv.prodSumDistrib (Fin m) ((Fin n × Fin 2) × Fin 2) (Fin 4)).trans
  ((Equiv.sumCongr (Equiv.prodAssoc (Fin m) (Fin n × Fin 2) (Fin 2)).symm W).trans
  (Equiv.sumProdDistrib (Fin m × (Fin n × Fin 2)) (Fin e) (Fin 2)).symm)))

def chainEdgeEquiv {m e : ℕ} (n : ℕ) :
    ((Fin m × (Fin n × Fin 2)) ⊕ Fin e) ≃ Fin (m*(n*2)+e) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

/-- An actual closed four-port network with m*(n+1) sites, each original site
replaced by a length-(n+1) chain and 2n fresh wires. -/
def chainWiring {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ClosedFourWiring (m*(n+1)) (m*(n*2)+e) :=
  (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((chainGlobalPortEquiv W n).trans
    (Equiv.prodCongr (chainEdgeEquiv n) (Equiv.refl _)))

def chainColors {m e : ℕ} (n : ℕ) (χ : Fin e → ColorIndex)
    (ψ : Fin m → Fin n → PairIndex) : Fin (m*(n*2)+e) → ColorIndex :=
  fun edge => match (chainEdgeEquiv n).symm edge with
    | Sum.inl (i,(t,leg)) => pairColor (ψ i t) leg
    | Sum.inr external => χ external

def pairedFunctionsEquiv (m n : ℕ) : (Fin m → Fin n → PairIndex) ≃
    ((Fin m × (Fin n × Fin 2)) → ColorIndex) :=
  (Equiv.arrowCongr (Equiv.refl _)
    (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv ColorIndex).symm)).trans
  ((Equiv.arrowCongr (Equiv.refl _) (Equiv.curry (Fin n) (Fin 2) ColorIndex).symm).trans
  (Equiv.curry (Fin m) (Fin n × Fin 2) ColorIndex).symm)

def chainColorsEquiv {m e : ℕ} (n : ℕ) :
    ((Fin e → ColorIndex) × (Fin m → Fin n → PairIndex)) ≃
      (Fin (m*(n*2)+e) → ColorIndex) :=
  (Equiv.prodComm _ _).trans
  ((Equiv.prodCongr (pairedFunctionsEquiv m n) (Equiv.refl _)).trans
  ((Equiv.sumArrowEquivProdArrow (Fin m × (Fin n × Fin 2)) (Fin e) ColorIndex).symm.trans
  (Equiv.arrowCongr (chainEdgeEquiv n) (Equiv.refl _))))

theorem chainColorsEquiv_apply {m e : ℕ} (n : ℕ) (χ : Fin e → ColorIndex)
    (ψ : Fin m → Fin n → PairIndex) :
    chainColorsEquiv n (χ,ψ) = chainColors n χ ψ := by
  funext edge
  change Sum.elim (fun q : Fin m × (Fin n × Fin 2) => pairColor (ψ q.1 q.2.1) q.2.2)
    χ ((chainEdgeEquiv n).symm edge) =
      (match (chainEdgeEquiv n).symm edge with
       | Sum.inl (i,(t,leg)) => pairColor (ψ i t) leg
       | Sum.inr external => χ external)
  cases (chainEdgeEquiv n).symm edge <;> rfl

theorem chain_global_portColor {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ)
    (χ : Fin e → ColorIndex) (ψ : Fin m → Fin n → PairIndex)
    (i : Fin m) (j : Fin (n+1)) (p : Fin 4) :
    (chainWiring W n).network.localColors (chainColors n χ ψ) (finProdFinEquiv (i,j)) p =
      chainLocalColors n (ψ i) (W.network.localColors χ i) j p := by
  unfold TensorNetwork.localColors ClosedFourWiring.network chainWiring chainColors
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Equiv.symm_apply_apply, Prod.map_apply]
  unfold chainGlobalPortEquiv chainLocalColors
  change _ = (match chainIncidence n (j,p) with
    | Sum.inl ((t,leg),_) => pairColor (ψ i t) leg
    | Sum.inr boundary => χ (W (i,boundary)).1)
  cases h : chainIncidence n (j,p) with
  | inl edge => simp [Equiv.prodAssoc, h]
  | inr boundary => simp [Equiv.prodAssoc, h]

/-- Equality of actual closed network contractions under replacing every site
with an explicit positive-length chain. -/
theorem chainWiring_evaluation {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ)
    (A : RealTensor4) :
    (chainWiring W n).network.evaluate (TensorNetwork.ofCurried A) =
      W.network.evaluate (TensorNetwork.ofCurried (realTensorPower A (n+1))) := by
  classical
  unfold TensorNetwork.evaluate TensorNetwork.evaluateAt
  rw [← (chainColorsEquiv n).sum_comp (fun colors =>
    ∏ vertex, TensorNetwork.ofCurried A ((chainWiring W n).network.localColors colors vertex))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp_rw [chainColorsEquiv_apply]
  have hvertices (ψ : Fin m → Fin n → PairIndex) :
      (∏ vertex, TensorNetwork.ofCurried A
        ((chainWiring W n).network.localColors (chainColors n χ ψ) vertex)) =
      ∏ i : Fin m, ∏ j : Fin (n+1),
        TensorNetwork.ofCurried A (chainLocalColors n (ψ i) (W.network.localColors χ i) j) := by
    rw [← finProdFinEquiv.prod_comp (fun vertex => TensorNetwork.ofCurried A
      ((chainWiring W n).network.localColors (chainColors n χ ψ) vertex))]
    rw [Fintype.prod_prod_type]
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    funext p
    exact chain_global_portColor W n χ ψ i j p
  simp_rw [hvertices]
  rw [← Fintype.prod_sum (fun (i : Fin m) (ψ : Fin n → PairIndex) =>
    ∏ j : Fin (n+1), TensorNetwork.ofCurried A
      (chainLocalColors n ψ (W.network.localColors χ i) j))]
  simp_rw [chain_local_evaluation]

/-- The actual f-only cubic query graph for the length-(n+1) sample. -/
def queryGraph {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ClosedColorGraph.CubicGraph ((m*(n+1))*6) ((m*(n+1))*7+(m*(n*2)+e)) :=
  expandedCubicGraph (chainWiring W n)

theorem queryGraph_evaluation {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ClosedColorGraph.fEvaluation (queryGraph W n) =
      W.network.evaluate
        (TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) (n+1))) /
        (2 : ℝ)^(6*m*(n+1)) := by
  unfold queryGraph
  rw [evaluate_Y_as_f_cubic, chainWiring_evaluation]
  congr 2
  ring

theorem queryGraph_real_evaluation {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ClosedColorGraph.realEvaluation (queryGraph W n) =
      W.network.evaluate
        (TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) (n+1))) := by
  unfold queryGraph
  rw [← evaluate_Y_as_closed_cubic, chainWiring_evaluation]

theorem queryGraph_squared_evaluation {m e : ℕ} (W : ClosedFourWiring m e) (n : ℕ) :
    ClosedColorGraph.fEvaluation (queryGraph W n)^2 =
      (W.network.evaluate
        (TensorNetwork.ofCurried (realTensorPower (interpretTensor Y) (n+1))))^2 /
        (2 : ℝ)^(12*m*(n+1)) := by
  rw [queryGraph_evaluation, div_pow, ← pow_mul]
  congr 2
  ring

#print axioms queryGraph_real_evaluation
#print axioms queryGraph_squared_evaluation

#print axioms chain_global_portColor
#print axioms chainWiring_evaluation
#print axioms queryGraph_evaluation

#print axioms chainLocalColors_formula
#print axioms chain_local_evaluation
#print axioms chainWiring

#print axioms pathEvaluation_eq_power
#print axioms chainIncidence
end Color.ChainGadget
