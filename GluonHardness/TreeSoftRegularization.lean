import GluonHardness.TreeChannelFactors
import GluonHardness.TreeSoftPowerBudget

/-! Per-diagram simultaneous-soft regularization. The recursive channel data
below will be supplied by actual subset-channel factorization. -/
noncomputable section
namespace Color.TreeSoftRegularization
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeCurrentContinuity
open TreeSoftHomogeneity TreeSoftPowerBudget TreeChannelFactors Filter Topology

structure Regularized (F : ℝ → Current) (d : ℤ) where
  regular : ℝ → Current
  continuous : ContinuousAt regular 0
  equation : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F t = t^(-d) • regular t

def Regularized.of_continuous (F : ℝ → Current) (hF : ContinuousAt F 0) :
    Regularized F 0 := ⟨F,hF,Eventually.of_forall (fun _ => by simp)⟩

theorem joinTwo_smul (p q : R4) (B C : Current) (x y : ℝ) :
    joinTwo p q (x • B) (y • C) = (x*y) • joinTwo p q B C := by
  simpa only [one_smul,one_mul] using joinTwo_scale p q B C 1 x y

def Regularized.joinTwo {A B : ℝ → Current} {a b : ℤ}
    (hA : Regularized A a) (hB : Regularized B b) (p q : ℝ → R4)
    (hp : ContinuousAt p 0) (hq : ContinuousAt q 0) :
    Regularized (fun t => TreeAmplitudeModel.joinTwo (p t) (q t) (A t) (B t)) (a+b) := by
  refine ⟨fun t => TreeAmplitudeModel.joinTwo (p t) (q t) (hA.regular t) (hB.regular t),
    continuousAt_joinTwo _ _ _ _ 0 hp hq hA.continuous hB.continuous,?_⟩
  filter_upwards [hA.equation,hB.equation,self_mem_nhdsWithin] with t ht hu hn
  rw [ht,hu,joinTwo_smul,← zpow_add₀ (show t ≠ 0 from hn)]
  congr 2
  ring

def Regularized.softJoinTwo {A B : ℝ → Current} {a b : ℤ}
    (hA : Regularized A a) (hB : Regularized B b) (p q : R4) :
    Regularized (fun t => TreeAmplitudeModel.joinTwo (t • p) (t • q) (A t) (B t)) (a+b-1) := by
  refine ⟨fun t => TreeAmplitudeModel.joinTwo p q (hA.regular t) (hB.regular t),
    continuousAt_joinTwo _ _ _ _ 0 continuousAt_const continuousAt_const hA.continuous hB.continuous,?_⟩
  filter_upwards [hA.equation,hB.equation,self_mem_nhdsWithin] with t ht hu hn
  rw [ht,hu,joinTwo_scale,cubic_power t (show t ≠ 0 from hn)]
  congr 2
  ring

def Regularized.joinThree {A B C : ℝ → Current} {a b c : ℤ}
    (hA : Regularized A a) (hB : Regularized B b) (hC : Regularized C c) :
    Regularized (fun t => TreeAmplitudeModel.joinThree (A t) (B t) (C t)) (a+b+c) := by
  refine ⟨fun t => TreeAmplitudeModel.joinThree (hA.regular t) (hB.regular t) (hC.regular t),
    continuousAt_joinThree _ _ _ 0 hA.continuous hB.continuous hC.continuous,?_⟩
  filter_upwards [hA.equation,hB.equation,hC.equation,self_mem_nhdsWithin] with t ht hu hv hn
  rw [ht,hu,hv,joinThree_scale,quartic_power t (show t ≠ 0 from hn)]
  congr 2
  ring

def Regularized.propagate {A : ℝ → Current} {a : ℤ} (hA : Regularized A a)
    {D : ℝ → ℝ} {d : ℕ} (hD : Factor D d) :
    Regularized (fun t => (D t)⁻¹ • A t) (a+d) := by
  refine ⟨fun t => (hD.unit t)⁻¹ • hA.regular t,
    (hD.continuous.inv₀ hD.nonzero).smul hA.continuous,?_⟩
  filter_upwards [hA.equation,hD.equation.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hd hn
  rw [ht,hd,mul_inv_rev,smul_smul,smul_smul]
  have he : (t^d)⁻¹ = t^(-(d : ℤ)) := by simp
  rw [he]
  have hz := zpow_add₀ (show t ≠ 0 from hn) (-(d : ℤ)) (-a)
  have he' : -((d : ℤ))-a = -(a+d) := by ring
  congr 1
  rw [mul_assoc,← hz]
  have he'' : -(d : ℤ)+ -a = -(a+d) := by ring
  rw [he'']
  ring

/-- Equality near the puncture transports a regularization without altering its unit. -/
def Regularized.congr {F G : ℝ → Current} {a : ℤ} (hF : Regularized F a)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), G t = F t) : Regularized G a := by
  refine ⟨hF.regular,hF.continuous,?_⟩
  filter_upwards [he,hF.equation] with t ht hu
  exact ht.trans hu

/-- Pure-soft subtree momenta carry one explicit soft factor. -/
theorem tree_momentum_pure {n : ℕ} (H : Finset (Fin n)) (p q : Fin n → R4)
    (t : ℝ) (hs : ∀ i ∉ H, p i = t • q i) (T : Tree n)
    (hT : hardCount H T = 0) : T.momentum p = t • T.momentum q := by
  induction T with
  | leaf i =>
    have hi : i ∉ H := by
      intro hi
      simp [hardCount,hi] at hT
    exact hs i hi
  | cubic T U ht hu =>
    simp only [hardCount] at hT
    simp only [Tree.momentum,ht (by omega),hu (by omega),smul_add]
  | quartic T U V ht hu hv =>
    simp only [hardCount] at hT
    simp only [Tree.momentum,ht (by omega),hu (by omega),hv (by omega),smul_add]

/-- Actual factorizations for every propagated nonleaf channel of a tree. -/
def FactoredTree {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (p : ℝ → Fin n → R4) : Tree n → Prop
  | .leaf _ => True
  | .cubic T U => FactoredTree H h p T ∧ FactoredTree H h p U ∧
      Nonempty (Factor (fun t => dot ((Tree.cubic T U).momentum (p t))
        ((Tree.cubic T U).momentum (p t))) (denominatorWeight h (hardCount H (.cubic T U))).toNat)
  | .quartic T U V => FactoredTree H h p T ∧ FactoredTree H h p U ∧ FactoredTree H h p V ∧
      Nonempty (Factor (fun t => dot ((Tree.quartic T U V).momentum (p t))
        ((Tree.quartic T U V).momentum (p t))) (denominatorWeight h (hardCount H (.quartic T U V))).toNat)

def AmputatedFactoredTree {n : ℕ} (H : Finset (Fin n)) (h : ℕ)
    (p : ℝ → Fin n → R4) : Tree n → Prop
  | .leaf _ => True
  | .cubic T U => FactoredTree H h p T ∧ FactoredTree H h p U
  | .quartic T U V => FactoredTree H h p T ∧ FactoredTree H h p U ∧ FactoredTree H h p V

theorem denominatorWeight_nonneg (h k : ℕ) : 0 ≤ denominatorWeight h k := by
  unfold denominatorWeight
  split_ifs <;> norm_num

/-- Each actual current is a Laurent monomial times a continuous current. -/
def tree_current_regularized {n : ℕ} (H : Finset (Fin n)) (h : ℕ)
    (p ε : ℝ → Fin n → R4) (q : Fin n → R4) (c : Fin n → ColorIndex)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∉ H, p t i = t • q i)
    (T : Tree n) (hF : FactoredTree H h p T) :
    Regularized (fun t => T.current (p t) (ε t) c) (currentPoleCost H h T) := by
  induction T with
  | leaf i =>
    apply Regularized.of_continuous
    exact tree_current_continuousAt p ε c 0 hp hε (.leaf i) trivial
  | cubic T U ihT ihU =>
    have hT := ihT hF.1
    have hU := ihU hF.2.1
    let hD := hF.2.2.some
    by_cases hz : hardCount H T + hardCount H U = 0
    · let hJ := hT.softJoinTwo hU (T.momentum q) (U.momentum q)
      let hJ' := hJ.congr (G := fun t => joinTwo (T.momentum (p t)) (U.momentum (p t))
          (T.current (p t) (ε t) c) (U.current (p t) (ε t) c)) (by
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht
        rw [tree_momentum_pure H (p t) q t ht T (by omega),
          tree_momentum_pure H (p t) q t ht U (by omega)])
      have hR := hJ'.propagate hD
      convert hR using 1
      all_goals simp only [Tree.current,Tree.momentum,currentPoleCost,hz,if_true,hardCount,
        Int.toNat_of_nonneg (denominatorWeight_nonneg h _)]
      all_goals omega
    · let hJ := hT.joinTwo hU _ _ (tree_momentum_continuousAt p 0 hp T)
        (tree_momentum_continuousAt p 0 hp U)
      have hR := hJ.propagate hD
      convert hR using 1
      all_goals simp only [Tree.current,Tree.momentum,currentPoleCost,hz,if_false,hardCount,
        Int.toNat_of_nonneg (denominatorWeight_nonneg h _)]
      all_goals omega
  | quartic T U V ihT ihU ihV =>
    have hT := ihT hF.1
    have hU := ihU hF.2.1
    have hV := ihV hF.2.2.1
    have hR := (hT.joinThree hU hV).propagate hF.2.2.2.some
    convert hR using 1
    all_goals simp only [Tree.current,Tree.momentum,currentPoleCost,hardCount,
      Int.toNat_of_nonneg (denominatorWeight_nonneg h _)]



/-- Amputation removes the root propagator; all child propagators remain actual. -/
def tree_amputated_regularized {n : ℕ} (H : Finset (Fin n)) (h : ℕ)
    (p ε : ℝ → Fin n → R4) (q : Fin n → R4) (c : Fin n → ColorIndex)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∉ H, p t i = t • q i)
    (T : Tree n) (hF : AmputatedFactoredTree H h p T) :
    Regularized (fun t => T.amputated (p t) (ε t) c) (amputatedPoleCost H h T) := by
  cases T with
  | leaf i =>
    apply Regularized.of_continuous
    exact tree_amputated_continuousAt p ε c 0 hp hε (.leaf i) trivial
  | cubic T U =>
    have hT := tree_current_regularized H h p ε q c hp hε hs T hF.1
    have hU := tree_current_regularized H h p ε q c hp hε hs U hF.2
    by_cases hz : hardCount H T + hardCount H U = 0
    · let hJ := hT.softJoinTwo hU (T.momentum q) (U.momentum q)
      have hR := hJ.congr (G := fun t => joinTwo (T.momentum (p t)) (U.momentum (p t))
          (T.current (p t) (ε t) c) (U.current (p t) (ε t) c)) (by
        filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with t ht
        rw [tree_momentum_pure H (p t) q t ht T (by omega),
          tree_momentum_pure H (p t) q t ht U (by omega)])
      simpa only [Tree.amputated,amputatedPoleCost,hz,if_true] using hR
    · have hR := hT.joinTwo hU _ _ (tree_momentum_continuousAt p 0 hp T)
        (tree_momentum_continuousAt p 0 hp U)
      simpa only [Tree.amputated,amputatedPoleCost,hz,if_false,sub_zero] using hR
  | quartic T U V =>
    exact (tree_current_regularized H h p ε q c hp hε hs T hF.1).joinThree
      (tree_current_regularized H h p ε q c hp hε hs U hF.2.1)
      (tree_current_regularized H h p ε q c hp hε hs V hF.2.2)

/-- A larger pole allowance only adds a nonnegative power to the regular part. -/
def Regularized.raise {F : ℝ → Current} {a : ℤ} (hF : Regularized F a)
    (b : ℤ) (hab : a ≤ b) : Regularized F b := by
  refine ⟨fun t => t^((b-a).toNat) • hF.regular t,
    (continuousAt_id.pow _).smul hF.continuous,?_⟩
  filter_upwards [hF.equation,self_mem_nhdsWithin] with t ht hn
  rw [ht,smul_smul]
  have hba : ((b-a).toNat : ℤ) = b-a := Int.toNat_of_nonneg (by omega)
  have he : t^((b-a).toNat) = t^(b-a) := by
    calc t^((b-a).toNat) = t^(((b-a).toNat : ℕ) : ℤ) := (zpow_natCast t _).symm
         _ = t^(b-a) := by rw [hba]
  rw [he,← zpow_add₀ (show t ≠ 0 from hn)]
  congr 2
  ring

def Regularized.sum {ι : Type*} [Fintype ι] {F : ι → ℝ → Current} {a : ℤ}
    (hF : ∀ i, Regularized (F i) a) : Regularized (fun t => ∑ i, F i t) a := by
  refine ⟨fun t => ∑ i, (hF i).regular t,
    continuousAt_sum Finset.univ _ 0 (fun i _ => (hF i).continuous),?_⟩
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, F i t = t^(-a) • (hF i).regular t :=
    Filter.eventually_all.mpr (fun i => (hF i).equation)
  filter_upwards [he] with t ht
  simp only [ht,Finset.smul_sum]

/-- Multiplying by the allowed number of soft powers has a continuous extension. -/
theorem Regularized.removable {F : ℝ → Current} {r : ℕ} (hF : Regularized F r) :
    ∃ B : ℝ → Current, ContinuousAt B 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), t^r • F t = B t := by
  refine ⟨hF.regular,hF.continuous,?_⟩
  filter_upwards [hF.equation,self_mem_nhdsWithin] with t ht hn
  rw [ht,smul_smul,zpow_neg,zpow_natCast,mul_inv_cancel₀ (pow_ne_zero r (show t ≠ 0 from hn)),one_smul]

/-- The exact combinatorial budget makes every amputated diagram removable
with one compensating soft power per soft external leaf. -/
def tree_amputated_soft_regularized {n : ℕ} (H : Finset (Fin n)) (h : ℕ) (hh : 2 ≤ h)
    (p ε : ℝ → Fin n → R4) (q : Fin n → R4) (c : Fin n → ColorIndex)
    (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∉ H, p t i = t • q i)
    (T : Tree n) (hT : hardCount H T = h) (hF : AmputatedFactoredTree H h p T) :
    Regularized (fun t => T.amputated (p t) (ε t) c) (softCount H T) :=
  (tree_amputated_regularized H h p ε q c hp hε hs T hF).raise _
    (amputatedPoleCost_bound H h hh T hT)

/-- Actual finite diagram sums inherit the same simultaneous-soft bound. -/
def amputatedCurrent_soft_regularized {n : ℕ} (H S : Finset (Fin n))
    (hh : 2 ≤ (S ∩ H).card) (p ε : ℝ → Fin n → R4) (q : Fin n → R4)
    (c : Fin n → ColorIndex) (hp : ContinuousAt p 0) (hε : ContinuousAt ε 0)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∉ H, p t i = t • q i)
    (hF : ∀ T : Diagram S, AmputatedFactoredTree H (S ∩ H).card p T.val) :
    Regularized (fun t => amputatedCurrent (p t) (ε t) c S) (S \ H).card := by
  have hT : ∀ T : Diagram S, Regularized (fun t => T.val.amputated (p t) (ε t) c) (S \ H).card := by
    intro T
    have hhT := tree_amputated_soft_regularized H (S ∩ H).card hh p ε q c hp hε hs
      T.val (diagram_hardCount H S T) (hF T)
    simpa only [diagram_softCount H S T] using hhT
  have hR := Regularized.sum hT
  apply hR.congr
  exact Eventually.of_forall (fun t => by
    unfold amputatedCurrent
    rw [Finset.sum_coe_sort])

#print axioms tree_current_regularized
#print axioms tree_amputated_soft_regularized
#print axioms amputatedCurrent_soft_regularized
#print axioms Regularized.removable
end Color.TreeSoftRegularization
