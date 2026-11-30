import GluonHardness.TreeSoftRegularization

/-! Laurent monomials and joint regularization on a punctured coordinate neighborhood. -/
noncomputable section
namespace Color.JointSoftRegularization
open Filter Topology
open scoped BigOperators

abbrev Parameter (m : ℕ) := Fin m → ℝ
abbrev Exponent (m : ℕ) := Fin m → ℤ

def offAxes (m : ℕ) : Set (Parameter m) := {t | ∀ i, t i ≠ 0}
def punctured (m : ℕ) : Filter (Parameter m) := 𝓝[offAxes m] 0
def monomial {m : ℕ} (d : Exponent m) (t : Parameter m) : ℝ := ∏ i, (t i)^(d i)

@[simp] theorem monomial_zero {m : ℕ} (t : Parameter m) : monomial 0 t = 1 := by
  simp [monomial]

theorem monomial_add {m : ℕ} (a b : Exponent m) (t : Parameter m)
    (ht : t ∈ offAxes m) : monomial (a+b) t = monomial a t*monomial b t := by
  simp only [monomial,Pi.add_apply,zpow_add₀ (ht _),Finset.prod_mul_distrib]

theorem monomial_neg {m : ℕ} (a : Exponent m) (t : Parameter m) :
    monomial (-a) t = (monomial a t)⁻¹ := by
  simp [monomial,Finset.prod_inv_distrib]

theorem monomial_nonzero {m : ℕ} (a : Exponent m) (t : Parameter m)
    (ht : t ∈ offAxes m) : monomial a t ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact zpow_ne_zero _ (ht i)

theorem monomial_continuous {m : ℕ} (a : Exponent m) (ha : ∀ i, 0 ≤ a i) :
    Continuous (monomial a) := by
  have he : monomial a = fun t : Parameter m => ∏ i, (t i)^((a i).toNat) := by
    funext t
    apply Finset.prod_congr rfl
    intro i _
    calc
      (t i)^(a i) = (t i)^(((a i).toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg (ha i)]
      _ = (t i)^((a i).toNat) := zpow_natCast _ _
  rw [he]
  fun_prop

structure UnitFactor {m : ℕ} (D : Parameter m → ℝ) (d : Exponent m) where
  unit : Parameter m → ℝ
  continuous : ContinuousAt unit 0
  nonzero : unit 0 ≠ 0
  equation : ∀ᶠ t in punctured m, D t = monomial d t*unit t

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Regularized (F : Parameter m → V) (d : Exponent m) where
  regular : Parameter m → V
  continuous : ContinuousAt regular 0
  equation : ∀ᶠ t in punctured m, F t = monomial (-d) t • regular t

def Regularized.of_continuous (F : Parameter m → V) (hF : ContinuousAt F 0) :
    Regularized F 0 := ⟨F,hF,Eventually.of_forall (fun t => by simp)⟩

def Regularized.congr {F G : Parameter m → V} {a : Exponent m}
    (hF : Regularized F a) (he : ∀ᶠ t in punctured m, G t = F t) : Regularized G a := by
  refine ⟨hF.regular,hF.continuous,?_⟩
  filter_upwards [he,hF.equation] with t ht hu
  exact ht.trans hu

def Regularized.add {F G : Parameter m → V} {a : Exponent m}
    (hF : Regularized F a) (hG : Regularized G a) : Regularized (fun t => F t+G t) a := by
  refine ⟨fun t => hF.regular t+hG.regular t,hF.continuous.add hG.continuous,?_⟩
  filter_upwards [hF.equation,hG.equation] with t ht hu
  rw [ht,hu,smul_add]

def Regularized.propagate {F : Parameter m → V} {a : Exponent m}
    (hF : Regularized F a) {D : Parameter m → ℝ} {d : Exponent m}
    (hD : UnitFactor D d) : Regularized (fun t => (D t)⁻¹ • F t) (a+d) := by
  refine ⟨fun t => (hD.unit t)⁻¹ • hF.regular t,
    (hD.continuous.inv₀ hD.nonzero).smul hF.continuous,?_⟩
  have hn : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hF.equation,hD.equation,hn] with t ht hd hn
  rw [ht,hd,mul_inv_rev,smul_smul,smul_smul]
  have he : -(a+d) = (-a)+(-d) := by ext i; simp; ring
  rw [he,monomial_add _ _ t hn]
  simp only [monomial_neg]
  congr 1
  ring

def Regularized.raise {F : Parameter m → V} {a r : Exponent m}
    (hF : Regularized F a) (hr : ∀ i, a i ≤ r i) : Regularized F r := by
  have hn : ∀ i, 0 ≤ (r-a) i := by intro i; exact sub_nonneg.mpr (hr i)
  refine ⟨fun t => monomial (r-a) t • hF.regular t,
    (monomial_continuous (r-a) hn).continuousAt.smul hF.continuous,?_⟩
  have haxes : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hF.equation,haxes] with t ht ha
  rw [ht,smul_smul,← monomial_add _ _ t ha]
  congr 2
  ext i
  simp
  ring

def Regularized.multiply_monomial {F : Parameter m → V} {a : Exponent m}
    (hF : Regularized F a) (b : Exponent m) :
    Regularized (fun t => monomial b t • F t) (a-b) := by
  refine ⟨hF.regular,hF.continuous,?_⟩
  have hn : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hF.equation,hn] with t ht ha
  rw [ht,smul_smul,← monomial_add _ _ t ha]
  congr 2
  ext i
  simp
  ring

def Regularized.bilinear {F G : Parameter m → V} {a b : Exponent m}
    (hF : Regularized F a) (hG : Regularized G b)
    (op : Parameter m → V → V → V)
    (hscale : ∀ t (x y : ℝ) (A B : V), op t (x • A) (y • B) = (x*y) • op t A B)
    (hcont : ContinuousAt (fun t => op t (hF.regular t) (hG.regular t)) 0) :
    Regularized (fun t => op t (F t) (G t)) (a+b) := by
  refine ⟨_,hcont,?_⟩
  have hn : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hF.equation,hG.equation,hn] with t ht hu ha
  rw [ht,hu,hscale,← monomial_add _ _ t ha]
  congr 2
  ext i
  simp
  ring

def Regularized.trilinear {F G H : Parameter m → V} {a b c : Exponent m}
    (hF : Regularized F a) (hG : Regularized G b) (hH : Regularized H c)
    (op : Parameter m → V → V → V → V)
    (hscale : ∀ t (x y z : ℝ) (A B C : V), op t (x • A) (y • B) (z • C) = (x*y*z) • op t A B C)
    (hcont : ContinuousAt (fun t => op t (hF.regular t) (hG.regular t) (hH.regular t)) 0) :
    Regularized (fun t => op t (F t) (G t) (H t)) (a+b+c) := by
  refine ⟨_,hcont,?_⟩
  have hn : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hF.equation,hG.equation,hH.equation,hn] with t ht hu hv ha
  rw [ht,hu,hv,hscale,← monomial_add _ _ t ha,← monomial_add _ _ t ha]
  congr 2
  ext i
  simp
  ring

def Regularized.sum {ι : Type*} [Fintype ι] {F : ι → Parameter m → V} {a : Exponent m}
    (hF : ∀ i, Regularized (F i) a) : Regularized (fun t => ∑ i, F i t) a := by
  refine ⟨fun t => ∑ i, (hF i).regular t,?_,?_⟩
  · exact tendsto_finsetSum _ (fun i _ => (hF i).continuous)
  · have he : ∀ᶠ t in punctured m, ∀ i, F i t = monomial (-a) t • (hF i).regular t :=
      Filter.eventually_all.mpr fun i => (hF i).equation
    filter_upwards [he] with t ht
    simp only [ht,Finset.smul_sum]

theorem Regularized.removable {F : Parameter m → V} {a r : Exponent m}
    (hF : Regularized F a) (hr : ∀ i, a i ≤ r i) :
    ∃ B : Parameter m → V, ContinuousAt B 0 ∧
      ∀ᶠ t in punctured m, monomial r t • F t = B t := by
  let hR := hF.raise hr
  refine ⟨hR.regular,hR.continuous,?_⟩
  have haxes : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hR.equation,haxes] with t ht ha
  rw [ht,smul_smul,monomial_neg,mul_inv_cancel₀ (monomial_nonzero r t ha),one_smul]

theorem Regularized.joint_limit {F : Parameter m → V} {a r : Exponent m}
    (hF : Regularized F a) (hr : ∀ i, a i ≤ r i) :
    Tendsto (fun t => monomial r t • F t) (punctured m) (𝓝 ((hF.raise hr).regular 0)) := by
  let hR := hF.raise hr
  have hc : Tendsto hR.regular (punctured m) (𝓝 (hR.regular 0)) :=
    hR.continuous.tendsto.mono_left nhdsWithin_le_nhds
  apply Tendsto.congr' _ hc
  have haxes : ∀ᶠ t in punctured m, t ∈ offAxes m := self_mem_nhdsWithin
  filter_upwards [hR.equation,haxes] with t ht ha
  rw [ht,smul_smul,monomial_neg,mul_inv_cancel₀ (monomial_nonzero r t ha),one_smul]

def diagonal (m : ℕ) (t : ℝ) : Parameter m := fun _ => t

theorem diagonal_tendsto (m : ℕ) :
    Tendsto (diagonal m) (𝓝[≠] (0 : ℝ)) (punctured m) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (diagonal m) := by unfold diagonal; fun_prop
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun _ => ht

theorem Regularized.diagonal_limit {F : Parameter m → V} {a r : Exponent m}
    (hF : Regularized F a) (hr : ∀ i, a i ≤ r i) :
    Tendsto (fun t : ℝ => monomial r (diagonal m t) • F (diagonal m t))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((hF.raise hr).regular 0)) :=
  (hF.joint_limit hr).comp (diagonal_tendsto m)

#print axioms monomial_continuous
#print axioms Regularized.propagate
#print axioms Regularized.raise
#print axioms Regularized.bilinear
#print axioms Regularized.trilinear
#print axioms Regularized.sum
#print axioms Regularized.removable
#print axioms Regularized.joint_limit
#print axioms Regularized.diagonal_limit
end Color.JointSoftRegularization
