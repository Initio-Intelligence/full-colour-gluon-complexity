import GluonHardness.PairProjectorCrossing
import GluonHardness.SplittingChannel

/-! Matrix signatures after a normalized antisymmetric split. The basis order
is singlet, decuplet pair, 27, symmetric octet, antisymmetric octet. -/
noncomputable section
namespace Color.SplitPairSignatures
open AdjointColor GadgetPowers RepeatedPairMoments PairProjectorCrossing Depolarization
open scoped Matrix Kronecker BigOperators
abbrev C8 := Matrix ColorIndex ColorIndex ℂ
abbrev phi := AdjointScalarKernel.channelMatrix

def split : Matrix PairIndex ColorIndex ℂ := fun uv b =>
  (interpret (G uv.1 uv.2 b) : ℂ) / (2*SplittingChannel.sqrtThree)

def V : Matrix (PairIndex × ColorIndex) PairIndex ℂ :=
  fun i j => if i.1.1=j.1 then split (i.1.2,i.2) j.2 else 0

def compress (O : Pair) : Pair := V.conjTranspose * (O ⊗ₖ (1 : C8)) * V

private theorem split_pair (u v w b d : ColorIndex) :
    star (split (u,v) b) * split (w,v) d =
      ((interpret (G u b v) * interpret (G w d v) / 12 : ℝ) : ℂ) := by
  simp only [split,star_div₀,star_mul',star_ofNat,SplittingChannel.sqrtThree_star,
    Complex.star_def,Complex.conj_ofReal,real_G_swap_last u b v,real_G_swap_last w d v,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,div_mul_div_comm]
  have hh : (2*SplittingChannel.sqrtThree)*(2*SplittingChannel.sqrtThree) = 12 := by
    linear_combination 4*SplittingChannel.sqrtThree_mul
  rw [hh]; simp only [map_neg,Complex.conj_ofReal]; ring

theorem compress_eq (O : Pair) :
    compress O = permuteL false (permuteL false O * phi) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  change (V.conjTranspose * (O ⊗ₖ (1 : C8)) * V) (a,b) (c,d) =
    (permute false O * phi) (a,c) (b,d)
  simp [V,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite,Finset.sum_mul,permute,apply_ite (starRingEnd ℂ),← Finset.ite_sum_zero]
  change (∑ w, ∑ v, ∑ u, star (split (u,v) b)*O (a,u) (c,w)*split (w,v) d) =
    ∑ u, ∑ w, O (a,u) (c,w) * (phiKernel u w b d : ℂ)
  rw [Finset.sum_comm (f := fun w v => ∑ u, star (split (u,v) b)*O (a,u) (c,w)*split (w,v) d)]
  simp only [phiKernel,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_ofNat,←Finset.sum_div,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have h := split_pair u v w b d
  push_cast at h
  linear_combination O (a,u) (c,w)*h

private def lambda (j : Fin 5) : ℂ := phiEigenvalue j

private theorem phi_mix : phi = mix lambda := by
  have h := congrArg Complex.ofRealHom.mapMatrix phiMatrix_decomposition
  simp only [map_sum] at h
  rw [show phi = _ from h]
  apply Finset.sum_congr rfl
  intro j _
  ext i l
  simp [Q,lambda,RingHom.mapMatrix_apply, Matrix.smul_apply]

def K (k : ℕ) : Pair := compress (moment k)

private def perm (pt : Bool) (v : Fin 5 → ℂ) (j : Fin 5) :=
  ∑ i, v i * ((coeff pt i j : ℂ)/120)

private def powers (k : ℕ) (j : Fin 5) : ℂ := (6*lambda j)^k
private def kRow (k : ℕ) : Fin 5 → ℂ :=
  perm false (fun j => perm false (perm true (powers k)) j * lambda j)

private theorem moment_mix (k : ℕ) : moment k = mix (perm true (powers k)) := by
  calc
    _ = permuteL true (transpose₂ (moment k)) := rfl
    _ = permuteL true (mix (powers k)) := by
      congr 1
      simpa [mix,powers,lambda] using moment_spectrum k
    _ = _ := permute_mix _ _

private theorem K_mix (k : ℕ) : K k = mix (kRow k) := by
  unfold K
  rw [compress_eq,moment_mix,phi_mix,permute_mix,mix_mul,permute_mix]
  rfl

private theorem scale_mix (z : ℂ) (v : Fin 5 → ℂ) :
    z • mix v = mix (fun j => z*v j) := by simp [mix,Finset.smul_sum,smul_smul]

private theorem sub_mix (v w : Fin 5 → ℂ) :
    mix v - mix w = mix (fun j => v j-w j) := by simp [mix,sub_smul,Finset.sum_sub_distrib]

private def eRow (v : Fin 5 → ℂ) : Fin 5 → ℂ :=
  perm true (fun j => 6*lambda j*perm true v j)

private theorem E_mix (v : Fin 5 → ℂ) : E (mix v) = mix (eRow v) := by
  have he : E (mix v) = permuteL true (-(RepeatedPairMoments.X * permuteL true (mix v)) -
      permuteL true (mix v)*RepeatedPairMoments.X) := congrArg transpose₂ (transpose₂_E (mix v))
  have hx : RepeatedPairMoments.X = mix (fun j => (-3 : ℂ)*lambda j) :=
    X_eq.trans ((congrArg (fun A : Pair => (-3 : ℂ) • A) phi_mix).trans (scale_mix _ _))
  rw [he,hx,permute_mix,mix_mul,mix_mul,←neg_one_smul ℂ (mix _),
    scale_mix,sub_mix,permute_mix]
  apply congrArg mix
  funext j
  unfold eRow perm
  apply Finset.sum_congr rfl
  intro i _
  ring

def spectralRow : Fin 5 → Fin 5 → ℂ := ![
  ![1,1,1,1,1],
  ![-3,0,1,-3/2,-3/2],
  ![0,3,20/3,0,6],
  ![-36,3,56/3,-18,6],
  ![-36,-3,56/3,-18,-6]]

def signature (t : Fin 5) : Pair := if t=4 then E (K 2) else K t.val

private def permQ (pt : Bool) (v : Fin 5 → ℚ) (j : Fin 5) : ℚ :=
  ∑ i, v i * ((coeff pt i j : ℚ)/120)

private def lQ : Fin 5 → ℚ := ![1,0,-1/3,1/2,1/2]
private def kQ (k : ℕ) : Fin 5 → ℚ :=
  permQ false (fun j => permQ false (permQ true (fun i => (6*lQ i)^k)) j*lQ j)
private def eQ (v : Fin 5 → ℚ) :=
  permQ true (fun j => 6*lQ j*permQ true v j)

private def rowsQ : Fin 5 → Fin 5 → ℚ := ![
  ![1,1,1,1,1], ![-3,0,1,-3/2,-3/2], ![0,3,20/3,0,6],
  ![-36,3,56/3,-18,6], ![-36,-3,56/3,-18,-6]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rows_checked : ∀ t j : Fin 5,
    (if t=4 then eQ (kQ 2) j else kQ t.val j) = rowsQ t j := by decide +kernel

private theorem perm_cast (pt : Bool) (v : Fin 5 → ℚ) :
    (fun j => (permQ pt v j : ℂ)) = perm pt (fun i => (v i : ℂ)) := by
  funext j; simp [permQ,perm]

private theorem l_cast : (fun j => (lQ j : ℂ)) = lambda := by
  funext j; fin_cases j <;> norm_num [lambda,phiEigenvalue,lQ]

private theorem k_cast (k : ℕ) : (fun j => (kQ k j : ℂ)) = kRow k := by
  have h (v : Fin 5 → ℚ) (pt : Bool) (j : Fin 5) := congrFun (perm_cast pt v) j
  have hl (j : Fin 5) := congrFun l_cast j
  funext j
  simp only [kQ,kRow,h,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,hl]
  rfl

private theorem e_cast (v : Fin 5 → ℚ) : (fun j => (eQ v j : ℂ)) = eRow (fun j => (v j : ℂ)) := by
  have h (v : Fin 5 → ℚ) (pt : Bool) (j : Fin 5) := congrFun (perm_cast pt v) j
  have hl (j : Fin 5) := congrFun l_cast j
  funext j
  simp only [eQ,eRow,h,Rat.cast_mul,Rat.cast_ofNat,hl]

theorem signature_expansion (t : Fin 5) : signature t = mix (spectralRow t) := by
  have rows (j : Fin 5) : (rowsQ t j : ℂ) = spectralRow t j := by
    fin_cases t <;> fin_cases j <;> norm_num [rowsQ,spectralRow]
  unfold signature
  split
  · rename_i ht
    rw [K_mix,E_mix,←k_cast,←e_cast]
    apply congrArg mix
    funext j
    rw [←rows,←rows_checked,if_pos ht]
  · rename_i ht
    rw [K_mix,←k_cast]
    apply congrArg mix
    funext j
    rw [←rows,←rows_checked,if_neg ht]

def weights : Fin 5 → ℂ := ![-1,2/3,13/36,-5/72,-1/24]

private theorem target_mix : Q 0 = mix (fun j => if j=0 then 1 else 0) := by
  simp [mix,ite_smul]

private theorem sum_mix (w : Fin 5 → ℂ) :
    (∑ i, w i • signature i) = mix (fun j => ∑ i, w i*spectralRow i j) := by
  simp only [signature_expansion,mix,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem singlet_identity : (∑ i, weights i • signature i) = Q 0 := by
  rw [sum_mix,target_mix]
  apply congrArg mix
  funext j
  fin_cases j <;> norm_num [Fin.sum_univ_five,spectralRow,weights]

theorem independent : LinearIndependent ℂ signature := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hz : (0 : Pair) = mix (fun _ => 0) := by simp [mix]
  rw [sum_mix,hz] at hc
  have h := mix_injective hc
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  norm_num [Fin.sum_univ_five,spectralRow] at h0 h1 h2 h3 h4
  fin_cases i
  · change c 0=0
    linear_combination (-1)*h0 + (2)*h3
  · change c 1=0
    linear_combination (2/3)*h0 + (4/3)*h1 + (-4/3)*h3 + (-2/3)*h4
  · change c 2=0
    linear_combination (13/36)*h0 + (1/9)*h1 + (3/20)*h2 + (-17/30)*h3 + (-1/18)*h4
  · change c 3=0
    linear_combination (-5/72)*h0 + (1/18)*h1 + (-3/40)*h2 + (1/30)*h3 + (1/18)*h4
  · change c 4=0
    linear_combination (-1/24)*h0 + (-1/6)*h1 + (3/40)*h2 + (2/15)*h3

theorem unique_weights (c : Fin 5 → ℂ) (h : (∑ i, c i • signature i)=Q 0) : c=weights := by
  have hh (j : Fin 5) := (Fintype.linearIndependent_iff.mp independent) (fun i => c i-weights i)
    (by simp only [sub_smul,Finset.sum_sub_distrib,h,singlet_identity,sub_self]) j
  funext j
  exact sub_eq_zero.mp (hh j)

theorem four_insufficient (c : Fin 4 → ℂ) :
    (∑ j, c j • K j.val) ≠ Q 0 := by
  intro h
  let v : Fin 5 → ℂ := Fin.snoc (α := fun _ => ℂ) c 0
  have hv : (∑ i, v i • signature i)=Q 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [v,Fin.snoc_last,zero_smul,add_zero,Fin.snoc_castSucc]
    convert h using 2 with j
    have hn : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
    simp [signature,hn]
  have hw := congrFun (unique_weights v hv) 4
  change (Fin.snoc (α := fun _ => ℂ) c 0 (Fin.last 4) : ℂ) = -1/24 at hw
  rw [Fin.snoc_last] at hw
  norm_num at hw

#print axioms signature_expansion
#print axioms singlet_identity
#print axioms four_insufficient
#print axioms unique_weights

theorem Q_sum : ∑ j, Q j = 1 := by
  simpa only [map_sum,map_one] using congrArg Complex.ofRealHom.mapMatrix projectorMatrix_sum

theorem K_zero : K 0=1 := by
  have h := signature_expansion 0
  change K 0 = _ at h
  convert h using 1
  rw [←Q_sum]
  unfold mix
  apply Finset.sum_congr rfl
  intro j _
  have hj : spectralRow 0 j=1 := by fin_cases j <;> rfl
  rw [hj,one_smul]

theorem K_one : K 1=RepeatedPairMoments.X := by
  have h := signature_expansion 1
  change K 1 = _ at h
  rw [h,X_eq]
  change _ = (-3 : ℂ) • phi
  rw [phi_mix,scale_mix]
  apply congrArg mix
  funext j
  fin_cases j <;> norm_num [lambda,spectralRow,phiEigenvalue]

private def basisRow (k j : Fin 5) : ℂ := if j=k then 1 else 0
private theorem basis_mix (j : Fin 5) : Q j = mix (basisRow j) := by simp [mix,basisRow,ite_smul]

theorem signature_difference : K 3-E (K 2) = (12 : ℂ) • Q 4 + (6 : ℂ) • Q 1 := by
  change signature 3-signature 4 = _
  rw [signature_expansion,signature_expansion,sub_mix,basis_mix 4,basis_mix 1,scale_mix,scale_mix]
  unfold mix
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←add_smul]
  congr 1
  fin_cases j <;> norm_num [spectralRow,basisRow]

/-- Written separating functional in the repository sector order. -/
def ell (v : Fin 5 → ℂ) : ℂ := 5*v 0 + 20*v 1 - 9*v 2 - 16*v 3

theorem ell_separates : (∀ t : Fin 4, ell (spectralRow t.castSucc)=0) ∧ ell (basisRow 0)=5 := by
  constructor
  · intro t; fin_cases t <;> norm_num [ell,spectralRow]
  · norm_num [ell,basisRow]

theorem four_independent : LinearIndependent ℂ (fun k : Fin 4 => K k.val) := by
  have h := independent.comp (fun i : Fin 4 => i.castSucc) (Fin.castSucc_injective 4)
  convert h using 1
  funext k
  change K k.val = signature k.castSucc
  have hn : k.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last k
  simp [signature,hn]

theorem singlet_response : E (Q 0) = (-3/4 : ℂ) • Q 4 := by
  rw [basis_mix 0,E_mix,basis_mix 4,scale_mix]
  apply congrArg mix
  funext j
  fin_cases j <;> norm_num [eRow,perm,Fin.sum_univ_five,basisRow,coeff,lambda,phiEigenvalue]

theorem singlet_multiplication : (2 : ℂ) • (RepeatedPairMoments.X * Q 0) = (-6 : ℂ) • Q 0 := by
  rw [X_eq]
  change _ • (((-3 : ℂ) • phi) * Q 0) = _
  rw [phi_mix,basis_mix 0,scale_mix,mix_mul,scale_mix,scale_mix]
  apply congrArg mix
  funext j
  fin_cases j <;> norm_num [basisRow,lambda,phiEigenvalue]

theorem multiplication_fails : E (Q 0) ≠ (2 : ℂ) • (RepeatedPairMoments.X * Q 0) := by
  rw [singlet_response,singlet_multiplication]
  intro h
  -- The singlet sector separates these two matrices.
  have hs := congrArg (fun A : Pair => (Q 0*A).trace) h
  simp only [Matrix.mul_smul,Q_mul] at hs
  simp only [show (0 : Fin 5) ≠ 4 by decide,ite_false,ite_true,smul_zero,Matrix.trace_zero,Matrix.trace_smul,Q_trace,smul_eq_mul] at hs
  norm_num [projectorRank] at hs

def pairTensor {r : ℕ} (ops : Fin r → Pair) :
    Matrix (Fin r → PairIndex) (Fin r → PairIndex) ℂ := fun x y => ∏ i, ops i (x i) (y i)

theorem disjoint_expansion (r : ℕ) :
    pairTensor (fun _ : Fin r => Q 0) =
      ∑ choices : Fin r → Fin 5, (∏ i, weights (choices i)) •
        pairTensor (fun i => signature (choices i)) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pairTensor]
  conv_lhs => rw [←singlet_identity]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem disjoint_expectation {r : ℕ} (rho : Matrix (Fin r → PairIndex) (Fin r → PairIndex) ℂ) :
    (rho * pairTensor (fun _ : Fin r => Q 0)).trace =
      ∑ choices : Fin r → Fin 5, (∏ i, weights (choices i)) *
        (rho * pairTensor (fun i => signature (choices i))).trace := by
  rw [disjoint_expansion,Finset.mul_sum,Matrix.trace_sum]
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

theorem expansion_count (r : ℕ) : Fintype.card (Fin r → Fin 5)=5^r := by simp

#print axioms disjoint_expectation

theorem swap_difference : K 3-E (K 2) = (3 : ℂ) • (1-swapMatrix)+(6 : ℂ) • Q 4 := by
  have hh : swapMatrix = mix (fun j => (8 : ℂ)*((coeff true 0 j : ℂ)/120)) := by
    have h := row_eq true 0
    change transpose₂ (Q 0) = _ at h
    rw [transpose₂_singlet] at h
    rw [← scale_mix,← h,smul_smul]
    norm_num
  rw [signature_difference,hh,basis_mix 4,basis_mix 1,←K_zero]
  have h := signature_expansion 0
  change K 0 = _ at h
  rw [h,sub_mix,scale_mix,scale_mix,scale_mix,scale_mix]
  unfold mix
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←add_smul,←add_smul]
  congr 1
  fin_cases j <;> norm_num [basisRow,coeff,spectralRow]

theorem first_four_rank :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j : Fin 4 => K j.val)))=4 := by
  rw [finrank_span_eq_card four_independent,Fintype.card_fin]

theorem five_rank : Module.finrank ℂ (Submodule.span ℂ (Set.range signature))=5 := by
  rw [finrank_span_eq_card independent,Fintype.card_fin]

def augmented (j : Fin 5) := Fin.snoc (α := fun _ => Pair) (fun k : Fin 4 => K k.val) (Q 0) j

theorem augmented_independent : LinearIndependent ℂ augmented := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h4 : c 4=0 := by
    by_contra hn
    apply four_insufficient (fun j => -(c 4)⁻¹*c j.castSucc)
    rw [Fin.sum_univ_castSucc] at hc
    simp only [augmented,Fin.snoc_castSucc,Fin.snoc_last] at hc
    change (∑ j : Fin 4,c j.castSucc • K j.val) + c 4 • Q 0 = 0 at hc
    have he := congrArg (fun A : Pair => -(c 4)⁻¹ • A) (eq_neg_of_add_eq_zero_left hc)
    simp only [Finset.smul_sum,smul_smul,smul_neg,neg_mul,inv_mul_cancel₀ hn,neg_smul,
      one_smul,neg_neg] at he
    simpa only [neg_mul,neg_smul] using he
  have hsum : ∑ j : Fin 4,c j.castSucc • K j.val = 0 := by
    rw [Fin.sum_univ_castSucc] at hc
    simpa only [augmented,Fin.snoc_castSucc,Fin.snoc_last,show Fin.last 4 = (4 : Fin 5) by rfl,
      h4,zero_smul,add_zero] using hc
  exact Fin.lastCases (by exact h4)
    (fun j => Fintype.linearIndependent_iff.mp four_independent (fun j => c j.castSucc) hsum j) i

theorem augmented_rank : Module.finrank ℂ (Submodule.span ℂ (Set.range augmented))=5 := by
  rw [finrank_span_eq_card augmented_independent,Fintype.card_fin]

#print axioms augmented_rank
#print axioms swap_difference

end Color.SplitPairSignatures
