import GluonHardness.SplitPairSignatures
import GluonHardness.ColorTensorInvariance
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Compression of the collective daughter charge at an open split. -/
noncomputable section
namespace Color.CollectiveSplitCompression
open AdjointColor ColorTensorInvariance RepeatedPairMoments SplitPairSignatures GadgetPowers
open scoped Matrix Kronecker ComplexOrder BigOperators
abbrev ThreeIndex := PairIndex × ColorIndex
abbrev Three := Matrix ThreeIndex ThreeIndex ℂ

def left (e : ColorIndex) : Pair := T e ⊗ₖ (1 : C8)
def right (e : ColorIndex) : Pair := (1 : C8) ⊗ₖ T e
def first (e : ColorIndex) : Three := left e ⊗ₖ (1 : C8)
def second (e : ColorIndex) : Three := right e ⊗ₖ (1 : C8)
def third (e : ColorIndex) : Three := (1 : Pair) ⊗ₖ T e

def pull (O : Three) : Pair := V.conjTranspose * O * V

theorem V_isometry : V.conjTranspose * V = 1 := by
  simpa only [K,moment,compress,Matrix.one_kronecker_one,Matrix.mul_one] using K_zero

theorem split_isometry : split.conjTranspose * split = 1 := by
  ext b d
  have h := congrFun (congrFun V_isometry (0,b)) (0,d)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,V,Matrix.one_apply,
    Fintype.sum_prod_type,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,←Finset.ite_sum_zero] using h

theorem split_intertwines (e : ColorIndex) :
    (left e+right e)*split = split*T e := by
  ext ⟨a,b⟩ d
  rw [Matrix.add_mul]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,left,right,
    Matrix.one_apply,ite_mul,mul_ite]
  have h := gC_invariant_two e a b d
  simp only [Finset.sum_add_distrib] at h
  have hh (i j k : ColorIndex) : T i j k = (-Complex.I/2)*gC i j k := by
    change adjointMatrix i j k = _
    rw [adjointMatrix_eq]; unfold gC; ring
  have hs (u v w : ColorIndex) : split (u,v) w = (2*SplittingChannel.sqrtThree)⁻¹ * gC u v w := by
    unfold split gC; ring
  simp only [hh,hs]
  have he (k : ColorIndex) := gC_antisymm e k d
  conv_rhs => simp only [he]
  let A := -Complex.I/2
  let B := (2*SplittingChannel.sqrtThree)⁻¹
  change (∑ x, A*gC e a x*(B*gC x b d)) + (∑ x, A*gC e b x*(B*gC a x d)) =
    ∑ x, B*gC a b x*(A*(-gC e d x))
  simp_rw [show ∀ x y : ℂ, A*x*(B*y)=(A*B)*(x*y) by intros; ring,
    show ∀ x y : ℂ, B*x*(A*(-y))= -((A*B)*(y*x)) by intros; ring,
    Finset.sum_neg_distrib,←Finset.mul_sum]
  rw [←mul_add,h,mul_neg]

theorem first_intertwines (e : ColorIndex) : first e * V = V * left e := by
  ext ⟨⟨a,u⟩,v⟩ ⟨c,d⟩
  simp [first,left,V,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
    ← Finset.ite_sum_zero,mul_comm]

theorem daughters_intertwine (e : ColorIndex) : (second e + third e)*V = V*right e := by
  ext ⟨⟨a,u⟩,v⟩ ⟨c,d⟩
  have h := congrFun (congrFun (split_intertwines e) (u,v)) d
  simp [Matrix.add_mul,Matrix.mul_apply,Fintype.sum_prod_type,left,right,
    Matrix.one_apply,ite_mul,mul_ite] at h
  by_cases hac : a=c <;>
    simp [second,third,right,V,Matrix.add_mul,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.one_apply,Prod.ext_iff,ite_mul,mul_ite,ite_and,← Finset.ite_sum_zero,hac,h]

private theorem herm_left (e : ColorIndex) : (left e).conjTranspose = left e := by
  rw [left,Matrix.conjTranspose_kronecker,adjoint_hermitian_matrix,Matrix.conjTranspose_one]
private theorem herm_right (e : ColorIndex) : (right e).conjTranspose = right e := by
  rw [right,Matrix.conjTranspose_kronecker,adjoint_hermitian_matrix,Matrix.conjTranspose_one]

private theorem pull_term {A B : Three} {P Q : Pair} (O : Three)
    (hA : A*V = V*P) (hB : B*V=V*Q) (ha : A.conjTranspose=A) (hp : P.conjTranspose=P) :
    pull (A*O*B) = P*pull O*Q := by
  have h := congrArg Matrix.conjTranspose hA
  simp only [Matrix.conjTranspose_mul,ha,hp] at h
  unfold pull
  calc
    _ = (V.conjTranspose*A)*O*(B*V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h,hB]; simp only [Matrix.mul_assoc]

def collective (O : Three) : Three :=
  ∑ e, (first e * O * (second e+third e) + (second e+third e)*O*first e)

theorem collective_compression (O : Three) : pull (collective O) = E (pull O) := by
  have hsum (f : ColorIndex → Three) : pull (∑ e, f e) = ∑ e, pull (f e) := by
    simp only [pull,Matrix.mul_sum,Matrix.sum_mul]
  have hadd (A B : Three) : pull (A+B)=pull A+pull B := by
    simp only [pull,Matrix.mul_add,Matrix.add_mul]
  rw [collective,hsum]
  apply Finset.sum_congr rfl
  intro e _
  have ha : (first e).conjTranspose = first e := by
    simp only [first,Matrix.conjTranspose_kronecker,herm_left,Matrix.conjTranspose_one]
  have hb : (second e+third e).conjTranspose = second e+third e := by
    simp only [second,third,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
      herm_right,Matrix.conjTranspose_one,adjoint_hermitian_matrix]
  rw [hadd,pull_term O (first_intertwines e) (daughters_intertwine e) ha (herm_left e),
    pull_term O (daughters_intertwine e) (first_intertwines e) hb (herm_right e)]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem symmetric_entries : ∀ (j : Fin 5) (a b c d : ColorIndex),
    scaledProjector j a b c d = scaledProjector j c d a b := by decide +kernel

theorem projector_hermitian (j : Fin 5) : (Q j).IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change star (((120 : ℝ)⁻¹ * interpret (scaledProjector j c d a b) : ℝ) : ℂ) = _
  rw [symmetric_entries j c d a b]
  simp only [Complex.star_def,Complex.conj_ofReal]
  rfl

theorem projector_rank (j : Fin 5) : ((Q j).rank : ℤ) = projectorRank j := by
  have h : Q j * Q j = Q j := by rw [Q_mul,if_pos rfl]
  have hi : IsIdempotentElem (Q j).toLin' := by
    change (Q j).toLin'.comp (Q j).toLin' = (Q j).toLin'
    rw [←Matrix.toLin'_mul,h]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
  rw [Matrix.trace_toLin'_eq] at ht
  change _ = ((Q j).rank : ℂ) at ht
  rw [Q_trace] at ht
  exact_mod_cast ht.symm

theorem E_one : E 1 = (2 : ℂ) • RepeatedPairMoments.X := by
  simp only [E,Matrix.mul_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [RepeatedPairMoments.X,Finset.sum_add_distrib,two_smul]

theorem E_one_not_positive : ¬(E 1).PosSemidef := by
  intro h
  have hp := h.conjTranspose_mul_mul_same (Q 0)
  rw [(projector_hermitian 0).eq, Matrix.mul_assoc, E_one,Matrix.smul_mul,
    singlet_multiplication,Matrix.mul_smul,Q_mul,if_pos rfl] at hp
  have htr := hp.trace_nonneg
  rw [Matrix.trace_smul,Q_trace] at htr
  norm_num [projectorRank,Complex.le_def] at htr

theorem ell_fifth : ell (spectralRow 4) = -120 := by norm_num [ell,spectralRow]

#print axioms split_intertwines
#print axioms collective_compression
#print axioms projector_rank
#print axioms E_one_not_positive

end Color.CollectiveSplitCompression
