import GluonHardness.TreeAmplitudeModel
import GluonHardness.ColorJacobi
import GluonHardness.ColorTensorInvariance

/-! Local Ward algebra for the actual tree vertices. These identities do not
assume a summed-current Ward identity or a soft theorem. -/
noncomputable section
namespace Color.TreeWard
open FourGluonSeed TreeAmplitudeModel
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

/-- Exact divergence of a cubic current, before imposing child transversality. -/
theorem cubic_divergence (p q B C : R4) :
    dot (p+q) (cubicCurrent p q (-(p+q)) B C) =
      (dot p p-dot q q)*dot B C + dot q B*dot q C-dot p B*dot p C := by
  simp only [dot, cubicCurrent, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem cubic_divergence_transverse (p q B C : R4)
    (hB : dot p B = 0) (hC : dot q C = 0) :
    dot (p+q) (cubicCurrent p q (-(p+q)) B C) =
      (dot p p-dot q q)*dot B C := by
  rw [cubic_divergence, hB, hC]
  ring

/-- The actual structure constants obey the four-index Jacobi contraction. -/
theorem jacobi_pair (a b c d : ColorIndex) :
    (∑ e : ColorIndex,
      (structureConstant a b e * structureConstant c d e -
      structureConstant a c e * structureConstant b d e +
      structureConstant a d e * structureConstant b c e)) = 0 := by
  have h := congrArg interpret (ColorJacobi.invariant_G a b c d)
  simp only [interpret_sum8_finset, interpret_add, interpret_mul, interpret_zero] at h
  have he : (∑ e : ColorIndex,
      (structureConstant a b e * structureConstant c d e -
      structureConstant a c e * structureConstant b d e +
      structureConstant a d e * structureConstant b c e)) =
      (∑ e : ColorIndex, (interpret (G a b e)*interpret (G e c d) +
        (interpret (G a c e)*interpret (G b e d) +
          interpret (G a d e)*interpret (G b c e)))) / 4 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    unfold structureConstant
    rw [AdjointColor.real_G_cyclic e c d, AdjointColor.real_G_swap_last b d e]
    ring
  rw [he, h, zero_div]

/-- Scalar remainder common to the three Jacobi color structures. -/
def jacobiKinematics (p q r B C D : R4) : ℝ :=
  dot (p-r) C * dot B D + dot (q-p) D * dot B C + dot (r-q) B * dot C D

set_option maxHeartbeats 2000000 in
/-- Pure Lorentz algebra behind the cubic/quartic Ward cancellation. No momentum
shell, conservation, or polarization constraints are needed in this identity. -/
theorem quartic_kinematic_defect (p q r B C D : R4) (x y z : ℝ) :
    x * (dot (p+q+r) C * dot B D - dot (p+q+r) D * dot B C -
      dot (cubicCurrent q r (-(q+r)) C D) B) +
    y * (dot (p+q+r) B * dot C D - dot (p+q+r) D * dot B C -
      dot (cubicCurrent p r (-(p+r)) B D) C) +
    z * (dot (p+q+r) B * dot C D - dot (p+q+r) C * dot B D -
      dot (cubicCurrent p q (-(p+q)) B C) D) =
    (x-y+z)*jacobiKinematics p q r B C D := by
  simp only [jacobiKinematics, dot, cubicCurrent, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Actual full-color quartic divergence cancels the three cubic-source terms.
This is a local identity, not an assumption of arbitrary-tree transversality. -/
theorem quartic_divergence (a b c d : ColorIndex) (p q r B C D : R4) :
    dot (p+q+r) (quarticVertex a b c d B C D) =
      ∑ e : ColorIndex,
        (structureConstant a b e * structureConstant c d e *
          dot (cubicCurrent q r (-(q+r)) C D) B +
        structureConstant a c e * structureConstant b d e *
          dot (cubicCurrent p r (-(p+r)) B D) C +
        structureConstant a d e * structureConstant b c e *
          dot (cubicCurrent p q (-(p+q)) B C) D) := by
  apply sub_eq_zero.mp
  rw [quarticVertex_contraction]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc
    _ = (∑ e : ColorIndex,
      (structureConstant a b e * structureConstant c d e -
      structureConstant a c e * structureConstant b d e +
      structureConstant a d e * structureConstant b c e)) *
        jacobiKinematics p q r B C D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      have h := quartic_kinematic_defect p q r B C D
        (structureConstant a b e * structureConstant c d e)
        (structureConstant a c e * structureConstant b d e)
        (structureConstant a d e * structureConstant b c e)
      linear_combination h
    _ = 0 := by rw [jacobi_pair, zero_mul]

/-- A three-leaf cubic exchange source with the first child a single leaf. -/
def exchangeSource (a b c d : ColorIndex) (p q r B C D : R4) : R4 :=
  ∑ e : ColorIndex, cubicVertex a b e p (q+r) B
    ((dot (q+r) (q+r))⁻¹ • cubicVertex e c d q r C D)

theorem pair_transverse (a b c : ColorIndex) (p q B C : R4)
    (hp : dot p p = 0) (hq : dot q q = 0)
    (hB : dot p B = 0) (hC : dot q C = 0) :
    dot (p+q) ((dot (p+q) (p+q))⁻¹ • cubicVertex a b c p q B C) = 0 := by
  rw [dot_smul_right, cubicVertex, dot_smul_right,
    cubic_divergence_transverse p q B C hB hC, hp, hq]
  ring

theorem exchangeSource_divergence (a b c d : ColorIndex) (p q r B C D : R4)
    (hp : dot p p = 0) (hq : dot q q = 0) (hr : dot r r = 0)
    (hB : dot p B = 0) (hC : dot q C = 0) (hD : dot r D = 0)
    (hqr : dot (q+r) (q+r) ≠ 0) :
    dot (p+q+r) (exchangeSource a b c d p q r B C D) =
      -(∑ e : ColorIndex, structureConstant a b e * structureConstant c d e *
        dot (cubicCurrent q r (-(q+r)) C D) B) := by
  unfold exchangeSource
  rw [dot_sum_right, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have ht := pair_transverse e c d q r C D hq hr hC hD
  rw [add_assoc, cubicVertex, dot_smul_right,
    cubic_divergence_transverse p (q+r) B _ hB ht, hp,
    dot_smul_right, cubicVertex, dot_smul_right, f_cyclic b e a,
    dot_comm B (cubicCurrent q r (-(q+r)) C D)]
  field_simp
  ring

/-- The complete amputated source with three labelled external leaves. -/
def tripleSource (a b c d : ColorIndex) (p q r B C D : R4) : R4 :=
  exchangeSource a b c d p q r B C D +
  exchangeSource a c b d q p r C B D +
  exchangeSource a d b c r p q D B C + quarticVertex a b c d B C D

/-- A proved off-shell Ward identity for the full three-leaf current. The total
momentum need not be null. All three internal channels are explicitly nonzero. -/
theorem tripleSource_transverse (a b c d : ColorIndex) (p q r B C D : R4)
    (hp : dot p p = 0) (hq : dot q q = 0) (hr : dot r r = 0)
    (hB : dot p B = 0) (hC : dot q C = 0) (hD : dot r D = 0)
    (hpq : dot (p+q) (p+q) ≠ 0) (hpr : dot (p+r) (p+r) ≠ 0)
    (hqr : dot (q+r) (q+r) ≠ 0) :
    dot (p+q+r) (tripleSource a b c d p q r B C D) = 0 := by
  unfold tripleSource
  simp only [dot_add_right]
  have h1 := exchangeSource_divergence a b c d p q r B C D hp hq hr hB hC hD hqr
  have h2 := exchangeSource_divergence a c b d q p r C B D hq hp hr hC hB hD hpr
  have h3 := exchangeSource_divergence a d b c r p q D B C hr hp hq hD hB hC hpq
  have he2 : q+p+r = p+q+r := by abel
  have he3 : r+p+q = p+q+r := by abel
  rw [he2] at h2
  rw [he3] at h3
  rw [h1, h2, h3, quartic_divergence]
  simp only [Finset.sum_add_distrib]
  ring

theorem rooted_tree_eq_exchangeSource (p ε : Fin 4 → R4) (c : Fin 4 → ColorIndex)
    (a : ColorIndex) (i j k : Fin 4) :
    (Tree.cubic (.leaf i) (.cubic (.leaf j) (.leaf k))).amputated p ε c a =
      exchangeSource a (c i) (c j) (c k) (p i) (p j) (p k) (ε i) (ε j) (ε k) := by
  simp only [Tree.amputated, Tree.momentum, Tree.current]
  rw [joinTwo_leaf_left]
  unfold exchangeSource
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.smul_apply, joinTwo_leaves]

theorem four_current_eq_triple (p ε : Fin 4 → R4) (c : Fin 4 → ColorIndex) (a : ColorIndex) :
    amputatedCurrent p ε c (Finset.univ.erase 0) a =
      tripleSource a (c 1) (c 2) (c 3) (p 1) (p 2) (p 3) (ε 1) (ε 2) (ε 3) := by
  unfold amputatedCurrent
  rw [four_diagrams]
  simp only [Finset.sum_apply]
  simp [fourTrees, Finset.sum_insert]
  have h2 : (Tree.cubic (.cubic (.leaf 1) (.leaf 2)) (.leaf 3)).amputated p ε c a =
      exchangeSource a (c 3) (c 1) (c 2) (p 3) (p 1) (p 2) (ε 3) (ε 1) (ε 2) := by
    change joinTwo _ _ _ _ a = _
    rw [joinTwo_swap]
    exact rooted_tree_eq_exchangeSource p ε c a 3 1 2
  have h3 : (Tree.cubic (.cubic (.leaf 1) (.leaf 3)) (.leaf 2)).amputated p ε c a =
      exchangeSource a (c 2) (c 1) (c 3) (p 2) (p 1) (p 3) (ε 2) (ε 1) (ε 3) := by
    change joinTwo _ _ _ _ a = _
    rw [joinTwo_swap]
    exact rooted_tree_eq_exchangeSource p ε c a 2 1 3
  rw [rooted_tree_eq_exchangeSource, h2, h3]
  simp only [Tree.amputated, Tree.current, joinThree_leaves, tripleSource]
  abel

/-- The actual four-point off-shell source is transverse to its total momentum. -/
theorem four_current_transverse (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex)
    (hε : ∀ i, dot (momentum i) (ε i) = 0) (a : ColorIndex) :
    dot (momentum 0) (amputatedCurrent momentum ε c (Finset.univ.erase 0) a) = 0 := by
  rw [four_current_eq_triple]
  have h12 : dot (momentum 1 + momentum 2) (momentum 1 + momentum 2) ≠ 0 := by
    norm_num [momentum, dot]
  have h13 : dot (momentum 1 + momentum 3) (momentum 1 + momentum 3) ≠ 0 := by
    norm_num [momentum, dot]
  have h23 : dot (momentum 2 + momentum 3) (momentum 2 + momentum 3) ≠ 0 := by
    norm_num [momentum, dot]
  have h := tripleSource_transverse a (c 1) (c 2) (c 3)
    (momentum 1) (momentum 2) (momentum 3) (ε 1) (ε 2) (ε 3)
    (momentum_null 1) (momentum_null 2) (momentum_null 3)
    (hε 1) (hε 2) (hε 3) h12 h13 h23
  have hs : momentum 1 + momentum 2 + momentum 3 = -momentum 0 := by
    funext μ
    fin_cases μ <;> norm_num [momentum]
  rw [hs] at h
  have hn (P J : R4) : dot (-P) J = -dot P J := by
    simp only [dot, Pi.neg_apply]
    ring
  rw [hn, neg_eq_zero] at h
  exact h

/-- Replacing the distinguished polarization by its momentum annihilates the
actual four-gluon tree amplitude. Other legs are transverse; no Ward premise is assumed. -/
theorem amplitude_four_ward (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex)
    (hε : ∀ i, i ≠ 0 → dot (momentum i) (ε i) = 0) :
    amplitude momentum (Function.update ε 0 (momentum 0)) c 0 = 0 := by
  have ht : ∀ i, dot (momentum i) ((Function.update ε 0 (momentum 0)) i) = 0 := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [Function.update_self, momentum_null]
    · simp only [Function.update_of_ne hi, hε i hi]
  have hw := four_current_transverse (Function.update ε 0 (momentum 0)) c ht (c 0)
  simp only [amplitude, Function.update_self, hw, Complex.ofReal_zero, mul_zero]

theorem seed_feynman_ward (ε : Fin 4 → R4) (c : Fin 4 → ColorIndex)
    (hε : ∀ i, i ≠ 0 → dot (momentum i) (ε i) = 0) :
    feynmanAmplitude (Function.update ε 0 (momentum 0)) c = 0 := by
  rw [← amplitude_four_eq]
  exact amplitude_four_ward ε c hε

def pairF (a b c d : ColorIndex) : ℝ :=
  ∑ e : ColorIndex, structureConstant a b e * structureConstant c d e

theorem pairF_eq_G (a b c d : ColorIndex) :
    pairF a b c d = (∑ e : ColorIndex, interpret (G a b e)*interpret (G c d e)) / 4 := by
  unfold pairF structureConstant
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem pairF_invariant (x a b c d : ColorIndex) :
    (∑ e : ColorIndex,
      (structureConstant x a e * pairF e b c d +
       structureConstant x b e * pairF a e c d +
       structureConstant x c e * pairF a b e d +
       structureConstant x d e * pairF a b c e)) = 0 := by
  have hc := congrArg Complex.re (ColorTensorInvariance.pairG_invariant x a b c d)
  simp [ColorTensorInvariance.gC, ColorTensorInvariance.pairG,
    Complex.mul_re] at hc
  simp_rw [pairF_eq_G]
  unfold structureConstant
  calc
    _ = (∑ e : ColorIndex,
      (interpret (G x a e) * (∑ f, interpret (G e b f)*interpret (G c d f)) +
       interpret (G x b e) * (∑ f, interpret (G a e f)*interpret (G c d f)) +
       interpret (G x c e) * (∑ f, interpret (G a b f)*interpret (G e d f)) +
       interpret (G x d e) * (∑ f, interpret (G a b f)*interpret (G c e f)))) / 8 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 0 := by rw [hc, zero_div]

theorem quartic_root_swap (a b c d : ColorIndex) (A B C D : R4) :
    dot B (quarticVertex b a c d A C D) = dot A (quarticVertex a b c d B C D) := by
  rw [quarticVertex_contraction, quarticVertex_contraction]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [f_swap b a e, dot_comm B A]
  ring

theorem quartic_root_third (a b c d : ColorIndex) (A B C D : R4) :
    dot C (quarticVertex c a b d A B D) = dot A (quarticVertex a b c d B C D) := by
  rw [quartic_root_swap]
  rw [quarticVertex_swap_first]

theorem quartic_root_fourth (a b c d : ColorIndex) (A B C D : R4) :
    dot D (quarticVertex d a b c A B C) = dot A (quarticVertex a b c d B C D) := by
  rw [quartic_root_swap]
  rw [quarticVertex_swap_first a b d c B D C, quarticVertex_swap_last a b c d B C D]

theorem quartic_contraction_pairF (a b c d : ColorIndex) (A B C D : R4) :
    dot A (quarticVertex a b c d B C D) =
      pairF a b c d * (dot A C * dot B D-dot A D * dot B C) +
      pairF a c b d * (dot A B * dot C D-dot A D * dot B C) +
      pairF a d b c * (dot A B * dot C D-dot A C * dot B D) :=
  quarticVertex_contraction a b c d A B C D

/-- Gauge invariance of the complete quartic scalar contraction, derived from
actual contracted-tensor invariance. -/
theorem quartic_color_invariant (x a b c d : ColorIndex) (A B C D : R4) :
    (∑ e : ColorIndex,
      (structureConstant x a e * dot A (quarticVertex e b c d B C D) +
       structureConstant x b e * dot A (quarticVertex a e c d B C D) +
       structureConstant x c e * dot A (quarticVertex a b e d B C D) +
       structureConstant x d e * dot A (quarticVertex a b c e B C D))) = 0 := by
  simp_rw [quartic_contraction_pairF]
  have hs := pairF_invariant x a b c d
  have ht := pairF_invariant x a c b d
  have hu := pairF_invariant x a d b c
  calc
    _ = (∑ e : ColorIndex,
      (structureConstant x a e * pairF e b c d +
       structureConstant x b e * pairF a e c d +
       structureConstant x c e * pairF a b e d +
       structureConstant x d e * pairF a b c e)) * (dot A C * dot B D-dot A D * dot B C) +
      (∑ e : ColorIndex,
      (structureConstant x a e * pairF e c b d +
       structureConstant x c e * pairF a e b d +
       structureConstant x b e * pairF a c e d +
       structureConstant x d e * pairF a c b e)) * (dot A B * dot C D-dot A D * dot B C) +
      (∑ e : ColorIndex,
      (structureConstant x a e * pairF e d b c +
       structureConstant x d e * pairF a e b c +
       structureConstant x b e * pairF a d e c +
       structureConstant x c e * pairF a d b e)) * (dot A B * dot C D-dot A C * dot B D) := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro e _
        ring
    _ = 0 := by rw [hs, ht, hu]; ring

/-- The four-child quartic-source terms cancel. This is the second local
nonlinear Ward identity needed for the all-multiplicity induction. -/
theorem quartic_source_cancellation (x a b c d : ColorIndex) (A B C D : R4) :
    (∑ e : ColorIndex,
      (structureConstant x a e * dot A (quarticVertex e b c d B C D) +
       structureConstant x b e * dot B (quarticVertex e a c d A C D) +
       structureConstant x c e * dot C (quarticVertex e a b d A B D) +
       structureConstant x d e * dot D (quarticVertex e a b c A B C))) = 0 := by
  calc
    _ = ∑ e : ColorIndex,
      (structureConstant x a e * dot A (quarticVertex e b c d B C D) +
       structureConstant x b e * dot A (quarticVertex a e c d B C D) +
       structureConstant x c e * dot A (quarticVertex a b e d B C D) +
       structureConstant x d e * dot A (quarticVertex a b c e B C D)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [quartic_root_swap a e c d A B C D,
        quartic_root_third a b e d A B C D, quartic_root_fourth a b c e A B C D]
    _ = 0 := quartic_color_invariant x a b c d A B C D

#print axioms quartic_source_cancellation
#print axioms four_current_eq_triple
#print axioms four_current_transverse
#print axioms amplitude_four_ward
#print axioms seed_feynman_ward
#print axioms exchangeSource_divergence
#print axioms tripleSource_transverse
#print axioms cubic_divergence
#print axioms cubic_divergence_transverse
#print axioms jacobi_pair
#print axioms quartic_kinematic_defect
#print axioms quartic_divergence
end Color.TreeWard
