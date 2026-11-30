import GluonHardness.SourceCycleCoefficient

/-! Four-leg coefficient in the ordinary determinant: the three pairings
survive alongside the single oriented cycle. -/
noncomputable section
open scoped BigOperators
namespace FourSourceDeterminant
open SourceCycleCoefficient Matrix
abbrev L := Fin 4
variable {κ K : Type*} [Fintype κ] [DecidableEq κ] [Field K] [CharZero K]
abbrev P (K : Type*) [CommRing K] := MvPolynomial L K

def pair (T : L → Block κ K) (z : L → K) (i j : L) : K :=
  (T i*T j).trace / (z i-z j)^2

private theorem pair_symm (T : L → Block κ K) (z : L → K) (i j : L) :
    pair T z j i = pair T z i j := by
  unfold pair; rw [Matrix.trace_mul_comm]; congr 1; ring

def mon (i j : L) (v : K) : P K := MvPolynomial.monomial (degree [i,j]) v

def pairs (f : L → L → K) : P K :=
  mon 0 1 (f 0 1) + mon 0 2 (f 0 2) + mon 0 3 (f 0 3) +
  mon 1 2 (f 1 2) + mon 1 3 (f 1 3) + mon 2 3 (f 2 3)

private theorem pair_degree (i j : L) : degree [j,i] = degree [i,j] := by simp [degree,add_comm]

private theorem order_one (T : L → Block κ K) (z : L → K) :
    PowerSeries.coeff 1 (PowerSeries.logOf (FormalLogDet.pencil (source (cauchy T z))).det) = 0 := by
  rw [FormalLogDet.coefficient _ 0]
  simp [Matrix.trace,source,cauchy]

private theorem order_two (T : L → Block κ K) (z : L → K) :
    PowerSeries.coeff 2 (PowerSeries.logOf (FormalLogDet.pencil (source (cauchy T z))).det) =
      pairs (pair T z) := by
  rw [FormalLogDet.coefficient _ 1,trace_power _ 1]
  have hc (i j : L) : (walk (cauchy T z) i i [j]).trace = -pair T z i j := by
    rw [cauchy_walk]
    have diff : z j-z i = -(z i-z j) := by ring
    simp only [edgeProduct,Matrix.trace_smul,smul_eq_mul,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,pair]
    rw [diff]
    simp only [div_eq_mul_inv,sq,_root_.mul_inv_rev,inv_neg]; ring
  have hsum (f : (Fin 1 → L) → P K) : (∑ w, f w) = ∑ j : L, f (fun _ => j) :=
    ((Equiv.funUnique (Fin 1) L).symm.sum_comp f).symm
  have hmap (r : ℚ) : algebraMap ℚ (P K) r = MvPolynomial.C (algebraMap ℚ K r) :=
    IsScalarTower.algebraMap_apply ℚ K (P K) r
  simp only [List.ofFn_succ,List.ofFn_zero,hc,hsum,hmap,Nat.cast_one,Finset.mul_sum,mul_add,
    MvPolynomial.C_mul_monomial,Fin.sum_univ_four]
  have q : algebraMap ℚ K (-1/(1+1:ℚ)) = -(2:K)⁻¹ := by norm_num
  have hd (i : L) : pair T z i i = 0 := by simp [pair]
  simp only [q,hd,mul_neg,neg_mul,neg_neg,mul_zero,MvPolynomial.monomial_zero,
    zero_add,add_zero,pairs,mon,mul_add,MvPolynomial.C_mul_monomial,q,hd,mul_neg,neg_mul,neg_neg,mul_zero,MvPolynomial.monomial_zero]
  -- Give both orientations of each pair the same exponent and coefficient.
  have swap (i j : L) : MvPolynomial.monomial (degree [j,i]) ((2:K)⁻¹*pair T z j i) =
      MvPolynomial.monomial (degree [i,j]) ((2:K)⁻¹*pair T z i j) := by rw [pair_degree i j,pair_symm T z i j]
  rw [swap 0 1,swap 0 2,swap 0 3,swap 1 2,swap 1 3,swap 2 3]
  have halves (i j : L) :
      MvPolynomial.monomial (degree [i,j]) ((2:K)⁻¹*pair T z i j) +
      MvPolynomial.monomial (degree [i,j]) ((2:K)⁻¹*pair T z i j) =
      MvPolynomial.monomial (degree [i,j]) (pair T z i j) := by
    rw [←map_add]; congr 1; ring_nf
  conv_rhs => simp only [← halves]
  abel_nf <;> simp [MvPolynomial.monomial_zero]

private theorem sum_squarefree (i j a b : L) :
    degree [i,j]+degree [a,b]=squarefree ↔ ∀ k : L, [i,j,a,b].count k=1 := by
  rw [←selects_all_once]
  have h : degree [i,j]+degree [a,b]=degree [i,j,a,b] := by simp [degree,add_assoc]
  rw [h]

theorem pairs_squared (f : L → L → K) :
    ((pairs f)^2).coeff squarefree =
      2*(f 0 1*f 2 3 + f 0 2*f 1 3 + f 0 3*f 1 2) := by
  simp only [pairs,mon,sq,add_mul,mul_add,MvPolynomial.coeff_add,
    MvPolynomial.monomial_mul_monomial,MvPolynomial.coeff_monomial,sum_squarefree]
  norm_num [Fin.forall_fin_succ,List.count_cons]
  <;> ring

def squarefreeDet (T : L → Block κ K) (z : L → K) : K :=
  (PowerSeries.coeff 4 (FormalLogDet.pencil (source (cauchy T z))).det).coeff squarefree

theorem determinant_squarefree (T : L → Block κ K) (z : L → K) :
    squarefreeDet T z =
      -colorCycle T z 3 0 + pair T z 0 1*pair T z 2 3 +
        pair T z 0 2*pair T z 1 3 + pair T z 0 3*pair T z 1 2 := by
  unfold squarefreeDet
  have h := FormalLogDet.degree_four (FormalLogDet.determinant_constant _) (order_one T z)
  rw [order_two] at h
  have hh := congrArg (fun p : P K => p.coeff squarefree) h
  simp only [two_mul,MvPolynomial.coeff_add,pairs_squared] at hh
  rw [color_source_identity T z 0 (n := 3) (by decide)] at hh
  linear_combination hh/2

end FourSourceDeterminant
