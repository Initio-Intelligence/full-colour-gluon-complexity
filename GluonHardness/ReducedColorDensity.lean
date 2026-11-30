import GluonHardness.IsotypicMultiplicityBlocks
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Partial tracing an invariant density under independent unitary factors
leaves an operator commuting with the retained representation. -/
namespace ReducedColorDensity
open scoped Matrix Kronecker BigOperators
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev A := Matrix I I ℂ
abbrev B := Matrix J J ℂ
abbrev Joint := Matrix (I × J) (I × J) ℂ

def block (O : Joint (I := I) (J := J)) (a b : I) : B (J := J) := fun u v => O (a,u) (b,v)

def reduce (O : Joint (I := I) (J := J)) : A (I := I) := fun a b => (block O a b).trace

private theorem daughter (W : B (J := J)) (O : Joint (I := I) (J := J))
    (hW : W.conjTranspose * W = 1) :
    reduce (((1 : A) ⊗ₖ W)*O*((1 : A) ⊗ₖ W.conjTranspose)) = reduce O := by
  ext a b
  have hb : block (((1 : A) ⊗ₖ W)*O*((1 : A) ⊗ₖ W.conjTranspose)) a b =
      W*(block O a b)*W.conjTranspose := by
    ext u v
    simp [block,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,
      ←Finset.ite_sum_zero]
  change (block _ a b).trace = _
  rw [hb,Matrix.trace_mul_comm,←Matrix.mul_assoc,hW,Matrix.one_mul]
  rfl

private theorem retained (U V : A (I := I)) (O : Joint (I := I) (J := J)) :
    reduce ((U ⊗ₖ (1 : B))*O*(V ⊗ₖ (1 : B))) = U * reduce O * V := by
  ext a b
  simp [reduce,block,Matrix.trace,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    ite_mul,mul_ite,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem partial_trace_conjugation (U : A (I := I)) (W : B (J := J))
    (O : Joint (I := I) (J := J)) (hW : W.conjTranspose*W=1) :
    reduce ((U ⊗ₖ W)*O*(U ⊗ₖ W).conjTranspose) = U * reduce O * U.conjTranspose := by
  have he : U ⊗ₖ W = (U ⊗ₖ (1 : B (J := J))) * ((1 : A (I := I)) ⊗ₖ W) := by
    rw [←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [he,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_one]
  calc
    _ = reduce ((U ⊗ₖ (1 : B))*(((1 : A) ⊗ₖ W)*O*((1 : A) ⊗ₖ W.conjTranspose))*
        (U.conjTranspose ⊗ₖ (1 : B))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [retained,daughter W O hW]

theorem invariant_reduction (U : A (I := I)) (W : B (J := J)) (O : Joint (I := I) (J := J))
    (hU : U.conjTranspose*U=1) (hW : W.conjTranspose*W=1) (h : (U ⊗ₖ W)*O*(U ⊗ₖ W).conjTranspose=O) :
    U*reduce O=reduce O*U := by
  have he := partial_trace_conjugation U W O hW
  rw [h] at he
  conv_rhs => rw [he,Matrix.mul_assoc _ U.conjTranspose U,hU,Matrix.mul_one]

#print axioms invariant_reduction
end ReducedColorDensity
