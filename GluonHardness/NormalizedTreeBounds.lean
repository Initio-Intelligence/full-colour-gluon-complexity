import GluonHardness.TreeVertexError

/-! Recursive component bounds for expressions built from the actual tree vertices.
Actual normalized kinematic factors are a separate instantiation obligation. -/
noncomputable section
namespace Color.NormalizedTreeBounds
open FourGluonSeed TreeAmplitudeModel TreeVertexBounds TreeVertexError

inductive Expression where
  | leaf : (ℝ → Current) → Expression
  | cubic : (ℝ → ℝ) → (ℝ → R4) → (ℝ → R4) → Expression → Expression → Expression
  | quartic : (ℝ → ℝ) → Expression → Expression → Expression → Expression
  | scale : (ℝ → ℝ) → Expression → Expression

def Expression.eval : Expression → ℝ → Current
  | .leaf F,t => F t
  | .cubic f p q T U,t => f t • joinTwo (p t) (q t) (T.eval t) (U.eval t)
  | .quartic f T U V,t => f t • joinThree (T.eval t) (U.eval t) (V.eval t)
  | .scale f T,t => f t • T.eval t

def Expression.weight : Expression → ℕ
  | .leaf _ => 1
  | .cubic _ _ _ T U => T.weight+U.weight+2
  | .quartic _ T U V => T.weight+U.weight+V.weight+1
  | .scale _ T => T.weight+1

def Expression.leafCount : Expression → ℕ
  | .leaf _ => 1
  | .cubic _ _ _ T U => T.leafCount+U.leafCount
  | .quartic _ T U V => T.leafCount+U.leafCount+V.leafCount
  | .scale _ T => T.leafCount

def Expression.scaleCount : Expression → ℕ
  | .leaf _ => 0
  | .cubic _ _ _ T U => T.scaleCount+U.scaleCount
  | .quartic _ T U V => T.scaleCount+U.scaleCount+V.scaleCount
  | .scale _ T => T.scaleCount+1

structure ScalarControl (f : ℝ → ℝ) (t K η : ℝ) : Prop where
  value : |f t| ≤ K
  origin : |f 0| ≤ K
  difference : |f t-f 0| ≤ K*η

structure VectorControl (f : ℝ → R4) (t K η : ℝ) : Prop where
  value : VectorBound (f t) K
  origin : VectorBound (f 0) K
  difference : VectorBound (f t-f 0) (K*η)

structure LeafControl (f : ℝ → Current) (t K η : ℝ) : Prop where
  value : CurrentBound (f t) K
  origin : CurrentBound (f 0) K
  difference : CurrentBound (f t-f 0) (K*η)

def Expression.Controlled : Expression → ℝ → ℝ → ℝ → Prop
  | .leaf F,t,K,η => LeafControl F t K η
  | .cubic f p q T U,t,K,η => ScalarControl f t K η ∧ VectorControl p t K η ∧
      VectorControl q t K η ∧ T.Controlled t K η ∧ U.Controlled t K η
  | .quartic f T U V,t,K,η => ScalarControl f t K η ∧
      T.Controlled t K η ∧ U.Controlled t K η ∧ V.Controlled t K η
  | .scale f T,t,K,η => ScalarControl f t K η ∧ T.Controlled t K η

def cap (K : ℝ) : ℝ := 262144*K

def Estimate (X Y : Current) (w : ℕ) (K η : ℝ) : Prop :=
  CurrentBound X ((cap K)^w) ∧ CurrentBound Y ((cap K)^w) ∧
    CurrentBound (X-Y) ((w : ℝ)*(cap K)^w*η)

theorem current_mono {X : Current} {A B : ℝ} (hX : CurrentBound X A) (hAB : A ≤ B) :
    CurrentBound X B := fun a μ => (hX a μ).trans hAB

theorem current_scale {X : Current} {f K A : ℝ} (hK : 0 ≤ K) (hf : |f| ≤ K)
    (hX : CurrentBound X A) : CurrentBound (f • X) (K*A) := by
  intro a μ
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul hf (hX a μ) (abs_nonneg _) hK

theorem scaled_difference {X Y : Current} {f g E K A D : ℝ}
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hf : |f-g| ≤ E) (hg : |g| ≤ K)
    (hX : CurrentBound X A) (hD : CurrentBound (X-Y) D) :
    CurrentBound (f • X-g • Y) (E*A+K*D) := by
  have he : f • X-g • Y=(f-g) • X+g • (X-Y) := by
    ext a μ
    simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [he]
  exact current_add (current_scale hE hf hX) (current_scale hK hg hD)

theorem cap_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ cap K := by unfold cap; positivity

theorem cap_ge {K : ℝ} (hK : 0 ≤ K) : K ≤ cap K := by unfold cap; linarith

theorem cubic_cap {K : ℝ} (hK : 0 ≤ K) (a b : ℕ) :
    2048*K*K*(cap K)^a*(cap K)^b ≤ (cap K)^(a+b+2) := by
  have hc : 2048*K*K ≤ (cap K)^2 := by unfold cap; nlinarith [sq_nonneg K]
  have hp := mul_le_mul_of_nonneg_left hc (mul_nonneg
    (pow_nonneg (cap_nonneg hK) a) (pow_nonneg (cap_nonneg hK) b))
  simpa only [pow_add] using (show 2048*K*K*(cap K)^a*(cap K)^b ≤
      (cap K)^a*(cap K)^b*(cap K)^2 by nlinarith [hp])

theorem quartic_cap {K : ℝ} (hK : 0 ≤ K) (a b c : ℕ) :
    98304*K*(cap K)^a*(cap K)^b*(cap K)^c ≤ (cap K)^(a+b+c+1) := by
  have hc : 98304*K ≤ cap K := by unfold cap; linarith
  have hp := mul_le_mul_of_nonneg_left hc (mul_nonneg
    (mul_nonneg (pow_nonneg (cap_nonneg hK) a) (pow_nonneg (cap_nonneg hK) b))
    (pow_nonneg (cap_nonneg hK) c))
  simpa only [pow_add,pow_one] using (show 98304*K*(cap K)^a*(cap K)^b*(cap K)^c ≤
      (cap K)^a*(cap K)^b*(cap K)^c*cap K by nlinarith [hp])

theorem scale_cap {K : ℝ} (hK : 0 ≤ K) (a : ℕ) : K*(cap K)^a ≤ (cap K)^(a+1) := by
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left (cap_ge hK) (pow_nonneg (cap_nonneg hK) a)]

theorem cubic_estimate (f : ℝ → ℝ) (p q : ℝ → R4) (t K η : ℝ) (a b : ℕ)
    (X X₀ Y Y₀ : Current) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hf : ScalarControl f t K η) (hp : VectorControl p t K η) (hq : VectorControl q t K η)
    (hX : Estimate X X₀ a K η) (hY : Estimate Y Y₀ b K η) :
    Estimate (f t • joinTwo (p t) (q t) X Y) (f 0 • joinTwo (p 0) (q 0) X₀ Y₀)
      (a+b+2) K η := by
  have hM := cap_nonneg hK
  have ha := pow_nonneg hM a
  have hb := pow_nonneg hM b
  have hj := joinTwo_bound hK ha hb hp.value hq.value hX.1 hY.1
  have hj₀ := joinTwo_bound hK ha hb hp.origin hq.origin hX.2.1 hY.2.1
  have hcap := cubic_cap hK a b
  have ht : CurrentBound (f t • joinTwo (p t) (q t) X Y)
      (2048*K*K*(cap K)^a*(cap K)^b) := by
    convert current_scale hK hf.value hj using 1
    ring
  have hzero : CurrentBound (f 0 • joinTwo (p 0) (q 0) X₀ Y₀)
      (2048*K*K*(cap K)^a*(cap K)^b) := by
    convert current_scale hK hf.origin hj₀ using 1
    ring
  refine ⟨current_mono ht hcap,current_mono hzero hcap,?_⟩
  have hdiff := joinTwo_error hK ha hb (mul_nonneg hK hη)
    (by positivity : 0 ≤ (a : ℝ)*(cap K)^a*η) (by positivity : 0 ≤ (b : ℝ)*(cap K)^b*η)
    hp.origin hq.origin hp.difference hq.difference hX.1 hX.2.1 hY.1 hX.2.2 hY.2.2
  have he := scaled_difference (mul_nonneg hK hη) hK hf.difference hf.origin hj hdiff
  have he' : CurrentBound (f t • joinTwo (p t) (q t) X Y-f 0 • joinTwo (p 0) (q 0) X₀ Y₀)
      (((a+b+2 : ℕ) : ℝ)*(2048*K*K*(cap K)^a*(cap K)^b)*η) := by
    convert he using 1
    push_cast
    ring
  apply current_mono he'
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg _)) hη

theorem quartic_estimate (f : ℝ → ℝ) (t K η : ℝ) (a b c : ℕ)
    (X X₀ Y Y₀ Z Z₀ : Current) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hf : ScalarControl f t K η) (hX : Estimate X X₀ a K η)
    (hY : Estimate Y Y₀ b K η) (hZ : Estimate Z Z₀ c K η) :
    Estimate (f t • joinThree X Y Z) (f 0 • joinThree X₀ Y₀ Z₀) (a+b+c+1) K η := by
  have hM := cap_nonneg hK
  have ha := pow_nonneg hM a
  have hb := pow_nonneg hM b
  have hc := pow_nonneg hM c
  have hj := joinThree_bound ha hb hc hX.1 hY.1 hZ.1
  have hj₀ := joinThree_bound ha hb hc hX.2.1 hY.2.1 hZ.2.1
  have hcap := quartic_cap hK a b c
  have ht : CurrentBound (f t • joinThree X Y Z)
      (98304*K*(cap K)^a*(cap K)^b*(cap K)^c) := by
    convert current_scale hK hf.value hj using 1
    ring
  have hzero : CurrentBound (f 0 • joinThree X₀ Y₀ Z₀)
      (98304*K*(cap K)^a*(cap K)^b*(cap K)^c) := by
    convert current_scale hK hf.origin hj₀ using 1
    ring
  refine ⟨current_mono ht hcap,current_mono hzero hcap,?_⟩
  have hdiff := joinThree_error ha hb hc
    (by positivity : 0 ≤ (a : ℝ)*(cap K)^a*η)
    (by positivity : 0 ≤ (b : ℝ)*(cap K)^b*η)
    (by positivity : 0 ≤ (c : ℝ)*(cap K)^c*η)
    hX.2.1 hY.1 hY.2.1 hZ.1 hX.2.2 hY.2.2 hZ.2.2
  have he := scaled_difference (mul_nonneg hK hη) hK hf.difference hf.origin hj hdiff
  have he' : CurrentBound (f t • joinThree X Y Z-f 0 • joinThree X₀ Y₀ Z₀)
      (((a+b+c+1 : ℕ) : ℝ)*(98304*K*(cap K)^a*(cap K)^b*(cap K)^c)*η) := by
    convert he using 1
    push_cast
    ring
  apply current_mono he'
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg _)) hη

theorem scale_estimate (f : ℝ → ℝ) (t K η : ℝ) (a : ℕ)
    (X X₀ : Current) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hf : ScalarControl f t K η) (hX : Estimate X X₀ a K η) :
    Estimate (f t • X) (f 0 • X₀) (a+1) K η := by
  have hcap := scale_cap hK a
  refine ⟨current_mono (current_scale hK hf.value hX.1) hcap,
    current_mono (current_scale hK hf.origin hX.2.1) hcap,?_⟩
  have he := scaled_difference (mul_nonneg hK hη) hK hf.difference hf.origin hX.1 hX.2.2
  have he' : CurrentBound (f t • X-f 0 • X₀) (((a+1 : ℕ) : ℝ)*(K*(cap K)^a)*η) := by
    convert he using 1
    push_cast
    ring
  apply current_mono he'
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg _)) hη

theorem expression_estimate (E : Expression) (t K η : ℝ) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hE : E.Controlled t K η) : Estimate (E.eval t) (E.eval 0) E.weight K η := by
  induction E with
  | leaf F =>
    have hb : K ≤ (cap K)^1 := by simpa only [pow_one] using cap_ge hK
    refine ⟨current_mono hE.value hb,current_mono hE.origin hb,?_⟩
    simpa only [Expression.eval,Expression.weight,Nat.cast_one,one_mul] using
      current_mono hE.difference (mul_le_mul_of_nonneg_right hb hη)
  | cubic f p q T U hT hU =>
    obtain ⟨hf,hp,hq,ht,hu⟩ := hE
    exact cubic_estimate f p q t K η T.weight U.weight _ _ _ _ hK hη hf hp hq (hT ht) (hU hu)
  | quartic f T U V hT hU hV =>
    obtain ⟨hf,ht,hu,hv⟩ := hE
    exact quartic_estimate f t K η T.weight U.weight V.weight _ _ _ _ _ _ hK hη hf (hT ht) (hU hu) (hV hv)
  | scale f T hT =>
    exact scale_estimate f t K η T.weight _ _ hK hη hE.1 (hT hE.2)

theorem eval_bound (E : Expression) (t K η : ℝ) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (hE : E.Controlled t K η) : CurrentBound (E.eval t) ((cap K)^E.weight) :=
  (expression_estimate E t K η (by linarith) hη hE).1

theorem eval_error (E : Expression) (t K η : ℝ) (hK : 1 ≤ K) (hη : 0 ≤ η)
    (hE : E.Controlled t K η) :
    CurrentBound (E.eval t-E.eval 0) ((E.weight : ℝ)*(cap K)^E.weight*η) :=
  (expression_estimate E t K η (by linarith) hη hE).2.2

theorem weight_add_two_le (E : Expression) : E.weight+2 ≤ 3*E.leafCount+E.scaleCount := by
  induction E <;> simp only [Expression.weight,Expression.leafCount,Expression.scaleCount] at * <;> omega

theorem weight_le (E : Expression) : E.weight ≤ 3*E.leafCount+E.scaleCount := by
  have := weight_add_two_le E
  omega

theorem weight_le_three_leafCount (E : Expression) (hE : E.scaleCount=0) : E.weight ≤ 3*E.leafCount := by
  have := weight_le E
  omega

#print axioms cubic_estimate
#print axioms quartic_estimate
#print axioms scale_estimate
#print axioms expression_estimate
#print axioms eval_bound
#print axioms eval_error
#print axioms weight_le_three_leafCount
#print axioms cubic_cap
end Color.NormalizedTreeBounds
