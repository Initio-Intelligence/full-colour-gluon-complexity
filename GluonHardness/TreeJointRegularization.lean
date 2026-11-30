import GluonHardness.JointSoftRegularization
import GluonHardness.MultiSoftJointChannels
import GluonHardness.TreeWeightedSoftBudget

/-! Actual cubic/quartic tree regularization in joint ratio coordinates. -/
noncomputable section
namespace Color.TreeJointRegularization
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeSoftPowerBudget
open JointSoftRegularization MultiSoftJointChannels Filter Topology

variable {m n : ℕ}

def currentCost (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ) (T : Tree n) : Exponent m :=
  fun j => currentPoleCost (H j) (h j) T

def amputatedCost (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ) (T : Tree n) : Exponent m :=
  fun j => amputatedPoleCost (H j) (h j) T

def channelExponent (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ) (T : Tree n) : Exponent m :=
  fun j => denominatorWeight (h j) (hardCount (H j) T)

def cubicExponent (H : Fin m → Finset (Fin n)) (T : Tree n) : Exponent m :=
  fun j => if hardCount (H j) T=0 then 1 else 0

/-- The common momentum factor at an actual cubic vertex; the divided momenta
are continuous functions supplied by explicit soft-tail sums. -/
structure MomentumFactor (p : Parameter m → Fin n → R4) (T U : Tree n) (b : Exponent m) where
  left : Parameter m → R4
  right : Parameter m → R4
  left_cont : ContinuousAt left 0
  right_cont : ContinuousAt right 0
  left_eq : ∀ᶠ t in punctured m, T.momentum (p t)=monomial b t • left t
  right_eq : ∀ᶠ t in punctured m, U.momentum (p t)=monomial b t • right t

def FactoredTree (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p : Parameter m → Fin n → R4) : Tree n → Prop
  | .leaf _ => True
  | .cubic T U => FactoredTree H h p T ∧ FactoredTree H h p U ∧
      Nonempty (MomentumFactor p T U (cubicExponent H (.cubic T U))) ∧
      Nonempty (UnitFactor (fun t => dot ((Tree.cubic T U).momentum (p t))
        ((Tree.cubic T U).momentum (p t))) (channelExponent H h (.cubic T U)))
  | .quartic T U V => FactoredTree H h p T ∧ FactoredTree H h p U ∧ FactoredTree H h p V ∧
      Nonempty (UnitFactor (fun t => dot ((Tree.quartic T U V).momentum (p t))
        ((Tree.quartic T U V).momentum (p t))) (channelExponent H h (.quartic T U V)))

def AmputatedFactoredTree (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p : Parameter m → Fin n → R4) : Tree n → Prop
  | .leaf _ => True
  | .cubic T U => FactoredTree H h p T ∧ FactoredTree H h p U ∧
      Nonempty (MomentumFactor p T U (cubicExponent H (.cubic T U)))
  | .quartic T U V => FactoredTree H h p T ∧ FactoredTree H h p U ∧ FactoredTree H h p V

theorem continuousAt_cubicVertex (a b c : ColorIndex) (p q B C : Parameter m → R4)
    (hp : ContinuousAt p 0) (hq : ContinuousAt q 0) (hB : ContinuousAt B 0) (hC : ContinuousAt C 0) :
    ContinuousAt (fun t => cubicVertex a b c (p t) (q t) (B t) (C t)) 0 := by
  change ContinuousAt ((fun _ : Parameter m => structureConstant b c a) •
    (fun t => cubicCurrent (p t) (q t) (-(p t+q t)) (B t) (C t))) 0
  apply continuousAt_const.smul
  apply continuousAt_pi.mpr
  intro μ
  exact ((continuousAt_dot B C 0 hB hC).mul
      ((continuousAt_pi.mp hp μ).sub (continuousAt_pi.mp hq μ))).add
    ((continuousAt_dot B _ 0 hB (hq.sub ((hp.add hq).neg))).mul (continuousAt_pi.mp hC μ))
      |>.add ((continuousAt_dot C _ 0 hC (((hp.add hq).neg).sub hp)).mul (continuousAt_pi.mp hB μ))

theorem continuousAt_quarticVertex (a b c d : ColorIndex) (B C D : Parameter m → R4)
    (hB : ContinuousAt B 0) (hC : ContinuousAt C 0) (hD : ContinuousAt D 0) :
    ContinuousAt (fun t => quarticVertex a b c d (B t) (C t) (D t)) 0 := by
  apply continuousAt_pi.mpr
  intro μ
  apply continuousAt_sum
  intro e _
  have hBC := continuousAt_dot B C 0 hB hC
  have hBD := continuousAt_dot B D 0 hB hD
  have hCD := continuousAt_dot C D 0 hC hD
  exact ((continuousAt_const.mul continuousAt_const).mul
    (((continuousAt_pi.mp hC μ).mul hBD).sub ((continuousAt_pi.mp hD μ).mul hBC))).add
    (((continuousAt_const.mul continuousAt_const).mul
      (((continuousAt_pi.mp hB μ).mul hCD).sub ((continuousAt_pi.mp hD μ).mul hBC))))
    |>.add ((continuousAt_const.mul continuousAt_const).mul
      (((continuousAt_pi.mp hB μ).mul hCD).sub ((continuousAt_pi.mp hC μ).mul hBD)))

theorem continuousAt_joinTwo (p q : Parameter m → R4) (B C : Parameter m → Current)
    (hp : ContinuousAt p 0) (hq : ContinuousAt q 0) (hB : ContinuousAt B 0) (hC : ContinuousAt C 0) :
    ContinuousAt (fun t => joinTwo (p t) (q t) (B t) (C t)) 0 := by
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_sum
  intro b _
  apply continuousAt_sum
  intro c _
  exact continuousAt_cubicVertex a b c _ _ _ _ hp hq (continuousAt_pi.mp hB b) (continuousAt_pi.mp hC c)

theorem continuousAt_joinThree (B C D : Parameter m → Current)
    (hB : ContinuousAt B 0) (hC : ContinuousAt C 0) (hD : ContinuousAt D 0) :
    ContinuousAt (fun t => joinThree (B t) (C t) (D t)) 0 := by
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_sum
  intro b _
  apply continuousAt_sum
  intro c _
  apply continuousAt_sum
  intro d _
  exact continuousAt_quarticVertex a b c d _ _ _
    (continuousAt_pi.mp hB b) (continuousAt_pi.mp hC c) (continuousAt_pi.mp hD d)

def regularized_cubic {p ε : Parameter m → Fin n → R4} (c : Fin n → ColorIndex)
    (T U : Tree n) {a b d : Exponent m}
    (hT : Regularized (fun t => T.current (p t) (ε t) c) a)
    (hU : Regularized (fun t => U.current (p t) (ε t) c) b)
    (hM : MomentumFactor p T U d) :
    Regularized (fun t => joinTwo (T.momentum (p t)) (U.momentum (p t))
      (T.current (p t) (ε t) c) (U.current (p t) (ε t) c)) (a+b-d) := by
  let hB := hT.bilinear hU (fun t => joinTwo (hM.left t) (hM.right t))
    (fun t x y A B => TreeSoftRegularization.joinTwo_smul _ _ _ _ x y)
    (continuousAt_joinTwo _ _ _ _ hM.left_cont hM.right_cont hT.continuous hU.continuous)
  let hR := hB.multiply_monomial d
  apply hR.congr
  filter_upwards [hM.left_eq,hM.right_eq] with t ht hu
  rw [ht,hu]
  simpa only [one_smul,mul_one] using TreeSoftHomogeneity.joinTwo_scale (hM.left t) (hM.right t)
    (T.current (p t) (ε t) c) (U.current (p t) (ε t) c) (monomial d t) 1 1

def regularized_quartic {p ε : Parameter m → Fin n → R4} (c : Fin n → ColorIndex)
    (T U V : Tree n) {a b d : Exponent m}
    (hT : Regularized (fun t => T.current (p t) (ε t) c) a)
    (hU : Regularized (fun t => U.current (p t) (ε t) c) b)
    (hV : Regularized (fun t => V.current (p t) (ε t) c) d) :
    Regularized (fun t => joinThree (T.current (p t) (ε t) c)
      (U.current (p t) (ε t) c) (V.current (p t) (ε t) c)) (a+b+d) :=
  hT.trilinear hU hV (fun _ => joinThree) (fun _ x y z A B C => TreeSoftHomogeneity.joinThree_scale A B C x y z)
    (continuousAt_joinThree _ _ _ hT.continuous hU.continuous hV.continuous)

def tree_current_regularized (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p ε : Parameter m → Fin n → R4) (c : Fin n → ColorIndex) (hε : ContinuousAt ε 0)
    (T : Tree n) (hF : FactoredTree H h p T) :
    Regularized (fun t => T.current (p t) (ε t) c) (currentCost H h T) := by
  induction T with
  | leaf i =>
    apply Regularized.of_continuous
    apply continuousAt_pi.mpr
    intro a
    by_cases ha : a=c i
    · simpa only [Tree.current,ha,if_true] using continuousAt_pi.mp hε i
    · simpa only [Tree.current,ha,if_false] using
        (continuousAt_const : ContinuousAt (fun _ : Parameter m => (0 : R4)) 0)
  | cubic T U ihT ihU =>
    have hR := (regularized_cubic c T U (ihT hF.1) (ihU hF.2.1) hF.2.2.1.some).propagate hF.2.2.2.some
    convert hR using 1
    · rfl
    · ext j
      simp only [currentCost,currentPoleCost,channelExponent,cubicExponent,hardCount,Pi.add_apply,Pi.sub_apply]
      omega
  | quartic T U V ihT ihU ihV =>
    exact (regularized_quartic c T U V (ihT hF.1) (ihU hF.2.1) (ihV hF.2.2.1)).propagate hF.2.2.2.some

def tree_amputated_regularized (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p ε : Parameter m → Fin n → R4) (c : Fin n → ColorIndex) (hε : ContinuousAt ε 0)
    (T : Tree n) (hF : AmputatedFactoredTree H h p T) :
    Regularized (fun t => T.amputated (p t) (ε t) c) (amputatedCost H h T) := by
  cases T with
  | leaf i =>
    apply Regularized.of_continuous
    apply continuousAt_pi.mpr
    intro a
    by_cases ha : a=c i
    · simpa only [Tree.amputated,ha,if_true] using continuousAt_pi.mp hε i
    · simpa only [Tree.amputated,ha,if_false] using
        (continuousAt_const : ContinuousAt (fun _ : Parameter m => (0 : R4)) 0)
  | cubic T U =>
    exact regularized_cubic c T U (tree_current_regularized H h p ε c hε T hF.1)
      (tree_current_regularized H h p ε c hε U hF.2.1) hF.2.2.some
  | quartic T U V =>
    exact regularized_quartic c T U V (tree_current_regularized H h p ε c hε T hF.1)
      (tree_current_regularized H h p ε c hε U hF.2.1)
      (tree_current_regularized H h p ε c hε V hF.2.2)


/-- Finite canonical diagram sums preserve a common coordinatewise allowance. -/
def amputatedCurrent_regularized (H : Fin m → Finset (Fin n)) (h : Fin m → ℕ)
    (p ε : Parameter m → Fin n → R4) (c : Fin n → ColorIndex) (hε : ContinuousAt ε 0)
    (S : Finset (Fin n)) (r : Exponent m)
    (hF : ∀ T : Diagram S, AmputatedFactoredTree H h p T.val)
    (hb : ∀ T : Diagram S, ∀ j, amputatedCost H h T.val j ≤ r j) :
    Regularized (fun t => amputatedCurrent (p t) (ε t) c S) r := by
  have hT : ∀ T : Diagram S, Regularized (fun t => T.val.amputated (p t) (ε t) c) r := by
    intro T
    exact (tree_amputated_regularized H h p ε c hε T.val (hF T)).raise (hb T)
  have hR := Regularized.sum hT
  apply hR.congr
  exact Eventually.of_forall (fun t => by unfold amputatedCurrent; rw [Finset.sum_coe_sort])

def softAllowance (m : ℕ) : Exponent m := fun j => (m : ℤ)-j.val

/-- The checked threshold tree budget applies in every coordinate separately. -/
def fullRoot_current_regularized (p ε : Parameter m → Fin (4+m) → R4)
    (c : Fin (4+m) → ColorIndex) (hε : ContinuousAt ε 0)
    (hF : ∀ T : Diagram (Finset.univ.erase (0 : Fin (4+m))),
      AmputatedFactoredTree TreeWeightedSoftBudget.hardSet (fun j => 3+j.val) p T.val) :
    Regularized (fun t => amputatedCurrent (p t) (ε t) c (Finset.univ.erase (0 : Fin (4+m))))
      (softAllowance m) :=
  amputatedCurrent_regularized TreeWeightedSoftBudget.hardSet (fun j => 3+j.val)
    p ε c hε _ _ hF (fun T j => TreeWeightedSoftBudget.threshold_budget j T)

/-- Exact root contraction and common phase preserve the current's joint regularization. -/
def amplitude_regularized (p ε : Parameter m → Fin n → R4)
    (c : Fin n → ColorIndex) (root : Fin n) (hε : ContinuousAt ε 0) (a : Exponent m)
    (hR : Regularized (fun t => amputatedCurrent (p t) (ε t) c (Finset.univ.erase root)) a) :
    Regularized (fun t => amplitude (p t) (ε t) c root) a := by
  refine ⟨fun t => -(Complex.I^(n-3)) * (dot (ε t root) (hR.regular t (c root)) : ℂ),?_,?_⟩
  · exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_dot _ _ 0 (continuousAt_pi.mp hε root) (continuousAt_pi.mp hR.continuous (c root))))
  · filter_upwards [hR.equation] with t ht
    unfold amplitude
    rw [ht]
    simp only [Pi.smul_apply,dot_smul_right,Complex.ofReal_mul,Complex.real_smul]
    ring

#print axioms regularized_cubic
#print axioms tree_current_regularized
#print axioms tree_amputated_regularized
#print axioms fullRoot_current_regularized
#print axioms amplitude_regularized
end Color.TreeJointRegularization
