import GluonHardness.AdjointScalarKernel
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Partial transpose of repeated dipole insertions on the identity.
All pair charges below are built from the Hermitian SU(3) adjoint matrices. -/
noncomputable section
namespace Color.RepeatedPairMoments
open GadgetPowers AdjointColor Depolarization DepolarizationMixing
open scoped Matrix Kronecker BigOperators
abbrev Pair := Matrix PairIndex PairIndex ℂ
abbrev T := adjointMatrix
abbrev Q (j : Fin 5) : Pair := Complex.ofRealHom.mapMatrix (projectorMatrix j)

def transpose₂ (O : Pair) : Pair := fun i j => O (i.1,j.2) (j.1,i.2)

theorem transpose₂_involution (O : Pair) : transpose₂ (transpose₂ O) = O := rfl

theorem transpose₂_one : transpose₂ 1 = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [transpose₂, Matrix.one_apply,Prod.ext_iff,eq_comm]

def X : Pair := ∑ e, T e ⊗ₖ T e

private theorem skew (e i j : ColorIndex) : T e j i = -T e i j := by
  simp only [adjointMatrix_eq,real_G_swap_last e i j,Complex.ofReal_neg]
  ring

theorem X_eq : X = (-3 : ℂ) • AdjointScalarKernel.channelMatrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have h := adjoint_kernel a b c d
  change (∑ e, T e a c * T e b d) = -3 * (phiKernel a b c d : ℂ)
  rw [← h]
  simp only [skew _ b d, mul_neg,Finset.sum_neg_distrib]
  ring

/-- One charge acts from the left and the other from the right, in both orders. -/
def E (O : Pair) : Pair :=
  ∑ e, ((T e ⊗ₖ (1 : Matrix ColorIndex ColorIndex ℂ))*O*((1 : Matrix ColorIndex ColorIndex ℂ) ⊗ₖ T e) +
    ((1 : Matrix ColorIndex ColorIndex ℂ) ⊗ₖ T e)*O*(T e ⊗ₖ (1 : Matrix ColorIndex ColorIndex ℂ)))

private theorem E_entry (O : Pair) (a b c d : ColorIndex) :
    E O (a,b) (c,d) = ∑ e, ((∑ v, ∑ u, T e a u*O (u,b) (c,v)*T e v d) +
      (∑ u, ∑ v, T e b v*O (a,v) (u,d)*T e u c)) := by
  simp [E,Matrix.sum_apply,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,ite_mul,mul_ite,Finset.sum_mul]

theorem transpose₂_E (O : Pair) :
    transpose₂ (E O) = -(X*transpose₂ O) - transpose₂ O*X := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [transpose₂,X,Finset.sum_mul,Finset.mul_sum,Matrix.neg_apply,Matrix.sub_apply,
    Matrix.sum_apply,E_entry,← Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type, Matrix.kronecker_apply,transpose₂]
  rw [Finset.sum_comm (f := fun v u => T e a u*O (u,d) (c,v)*T e v b)]
  simp only [sub_eq_add_neg, ←Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro u _ <;>
    apply Finset.sum_congr rfl <;> intro v _
  · rw [skew e b v]; ring
  · rw [skew e v d]; ring

def moment : ℕ → Pair
  | 0 => 1
  | k+1 => E (moment k)

theorem transpose₂_moment (k : ℕ) : transpose₂ (moment k) = (-2 • X)^k := by
  induction k with
  | zero => simp [moment,transpose₂_one]
  | succ k ih =>
    rw [moment,transpose₂_E,ih,pow_succ]
    have h : Commute X ((-2 : ℤ) • X) := by
      exact (Commute.refl X).smul_right (-2 : ℤ)
    rw [(h.pow_right k).eq,Matrix.mul_smul]
    abel

theorem moment_spectrum (k : ℕ) :
    transpose₂ (moment k) = ∑ j : Fin 5, ((6*phiEigenvalue j : ℝ)^k : ℂ) • Q j := by
  rw [transpose₂_moment,X_eq]
  have h := congrArg Complex.ofRealHom.mapMatrix (phiMatrix_power k)
  simp only [map_pow,map_sum] at h
  have hs : (-2 : ℤ) • ((-3 : ℂ) • AdjointScalarKernel.channelMatrix) =
      (6 : ℂ) • AdjointScalarKernel.channelMatrix := by
    ext i j
    simp [zsmul_eq_mul]; ring
  rw [hs,smul_pow,show AdjointScalarKernel.channelMatrix^k = _ from h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ext i l
  simp [Q,RingHom.mapMatrix_apply,Matrix.smul_apply,mul_pow,mul_assoc]

def swapMatrix : Pair := fun i j => if i.1=j.2 ∧ i.2=j.1 then 1 else 0

theorem transpose₂_singlet : transpose₂ (Q 0) = (1/8 : ℂ) • swapMatrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [transpose₂,Q,swapMatrix,singlet_entry,Matrix.smul_apply,mul_ite,eq_comm]
  split <;> norm_num

theorem Q_mul (i j : Fin 5) : Q i * Q j = if i=j then Q i else 0 := by
  have h := congrArg Complex.ofRealHom.mapMatrix (projectorMatrix_mul i j)
  by_cases he : i=j <;> simpa only [he,ite_true,ite_false,map_mul,map_zero] using h

theorem Q_trace (i : Fin 5) : (Q i).trace = (projectorRank i : ℂ) := by
  have h := congrArg interpret (scaled_projector_trace i)
  simp only [tensorTrace,interpret_sum8_finset] at h
  have hr : (projectorMatrix i).trace = (projectorRank i : ℝ) := by
    simp only [projectorMatrix,Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,tensorMatrix,interpretTensor,smul_eq_mul,←Finset.mul_sum]
    change (120 : ℝ)⁻¹ * _ = _
    rw [h]; norm_num [interpret]; ring
  simpa [Q, Matrix.trace] using congrArg ((↑) : ℝ → ℂ) hr

theorem mul_swap (O : Pair) (a b c d : ColorIndex) :
    (O*swapMatrix) (a,b) (c,d) = O (a,b) (d,c) := by
  simp [Matrix.mul_apply,swapMatrix,Fintype.sum_prod_type,mul_ite,ite_and]

private theorem even_octet : ∀ a b c d : ColorIndex,
    scaledProjector 3 a b d c = scaledProjector 3 a b c d := by decide +kernel
private theorem odd_octet : ∀ a b c d : ColorIndex,
    scaledProjector 4 a b d c = ZRoot3.neg (scaledProjector 4 a b c d) := by decide +kernel

theorem octet_swap : Q 3*swapMatrix=Q 3 ∧ Q 4*swapMatrix= -Q 4 := by
  constructor <;> ext ⟨a,b⟩ ⟨c,d⟩ <;> rw [mul_swap]
  · change (((120 : ℝ)⁻¹ * interpret (scaledProjector 3 a b d c) : ℝ) : ℂ) = _
    rw [even_octet]
    rfl
  · change (((120 : ℝ)⁻¹ * interpret (scaledProjector 4 a b d c) : ℝ) : ℂ) = -_
    rw [odd_octet,interpret_neg,mul_neg,Complex.ofReal_neg]
    rfl

def reshuffle : Pair →ₗ[ℂ] Pair where
  toFun := transpose₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectorTrace (j : Fin 5) : Pair →ₗ[ℂ] ℂ where
  toFun O := (Q j * transpose₂ O).trace
  map_add' A B := by
    change (Q j * (transpose₂ A + transpose₂ B)).trace = _
    rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c A := by
    change (Q j * (c • transpose₂ A)).trace = _
    rw [Matrix.mul_smul,Matrix.trace_smul]; rfl

theorem sector_moment (j : Fin 5) (k : ℕ) :
    sectorTrace j (moment k) = ((6*phiEigenvalue j : ℝ)^k : ℂ) * projectorRank j := by
  change (Q j * transpose₂ (moment k)).trace = _
  rw [moment_spectrum,Finset.mul_sum]
  simp only [Matrix.mul_smul,Q_mul,smul_ite,smul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Matrix.trace_smul,Q_trace,smul_eq_mul]

def witness : Pair →ₗ[ℂ] ℂ := sectorTrace 3 - sectorTrace 4

theorem witness_moment (k : ℕ) : witness (moment k)=0 := by
  simp [witness,sector_moment,phiEigenvalue,projectorRank]

theorem witness_singlet : witness (Q 0)=2 := by
  change (Q 3 * transpose₂ (Q 0)).trace - (Q 4 * transpose₂ (Q 0)).trace = 2
  rw [transpose₂_singlet, Matrix.mul_smul,Matrix.mul_smul,octet_swap.1,octet_swap.2]
  rw [Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_neg,Q_trace,Q_trace]
  norm_num [projectorRank]

def reachable : Submodule ℂ Pair := Submodule.span ℂ (Set.range moment)

theorem singlet_not_reachable : Q 0 ∉ reachable := by
  have h : reachable ≤ LinearMap.ker witness := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact witness_moment k
  intro hs
  have hz : witness (Q 0)=0 := h hs
  rw [witness_singlet] at hz
  norm_num at hz

theorem singlet_not_in_closure : Q 0 ∉ closure (reachable : Set Pair) := by
  rw [reachable.closed_of_finiteDimensional.closure_eq]
  exact singlet_not_reachable

#print axioms transpose₂_E
#print axioms transpose₂_moment
#print axioms singlet_not_in_closure

theorem hs_isometry (A : Pair) :
    (∑ i, ∑ j, Complex.normSq (transpose₂ A i j)) = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [Fintype.sum_prod_type,transpose₂]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

theorem moment_recurrence (k : ℕ) :
    moment (k+4) = (7 : ℂ) • moment (k+3) - (36 : ℂ) • moment (k+1) := by
  apply (Function.Involutive.injective transpose₂_involution)
  change reshuffle (moment (k+4)) = reshuffle ((7 : ℂ) • moment (k+3) - (36 : ℂ) • moment (k+1))
  rw [map_sub,map_smul,map_smul]
  change transpose₂ (moment (k+4)) = (7 : ℂ) • transpose₂ (moment (k+3)) - (36 : ℂ) • transpose₂ (moment (k+1))
  simp only [moment_spectrum,Finset.smul_sum,smul_smul,← Finset.sum_sub_distrib,← sub_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  fin_cases j <;> norm_num [phiEigenvalue,pow_add] <;> ring

abbrev firstFour (k : Fin 4) : Pair := moment k.val

theorem reachable_eq : reachable = Submodule.span ℂ (Set.range firstFour) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k<4
      · exact Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
      · obtain ⟨t,rfl⟩ : ∃ t, k=t+4 := ⟨k-4,by omega⟩
        rw [moment_recurrence]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (ih _ (by omega)))
          (Submodule.smul_mem _ _ (ih _ (by omega)))
  · apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨k.val,rfl⟩

theorem firstFour_independent : LinearIndependent ℂ firstFour := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hv (j : Fin 5) := congrArg (sectorTrace j) hc
  simp only [map_sum,map_smul,map_zero,firstFour,sector_moment,smul_eq_mul] at hv
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  norm_num [Fin.sum_univ_four,phiEigenvalue,projectorRank] at h0 h1 h2 h3
  fin_cases i
  · exact h1
  · change c 1=0
    linear_combination -h0/24 - h2/120 + h3/30
  · change c 2=0
    linear_combination -h0/144 - 7*h1/36 + h2/240 + h3/90
  · change c 3=0
    linear_combination h0/144 + h1/36 - h2/2160 - h3/360


theorem reachable_dimension : Module.finrank ℂ reachable = 4 := by
  rw [reachable_eq,finrank_span_eq_card firstFour_independent,Fintype.card_fin]

theorem casimir_singlet_polynomial :
    Q 0 = (-1/18 : ℂ) • ((X+(3/2 : ℂ) • (1 : Pair))*X*(X-1)) := by
  have h := congrArg Complex.ofRealHom.mapMatrix AdjointScalarKernel.singlet_polynomial
  simp only [map_nsmul,map_pow,map_add] at h
  rw [X_eq]
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_add,smul_sub,smul_smul,←pow_succ]
  ext i j
  have he := congrFun (congrFun h i) j
  change 6 • (AdjointScalarKernel.channelMatrix^3) i j =
    (AdjointScalarKernel.channelMatrix^2) i j + AdjointScalarKernel.channelMatrix i j +
      4 • (Q 0) i j at he
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,nsmul_eq_mul] at *
  simp only [pow_succ,pow_zero,one_mul] at he
  linear_combination -he/4

#print axioms reachable_dimension
#print axioms casimir_singlet_polynomial

end Color.RepeatedPairMoments
