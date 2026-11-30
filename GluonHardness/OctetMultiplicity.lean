import GluonHardness.CollectiveSplitCompression

/-! Coherence between the two equivalent adjoint copies in the two-gluon
color space, with their concrete normalized f and d embeddings. -/
noncomputable section
namespace Color.OctetMultiplicity
open RepeatedPairMoments SplitPairSignatures CollectiveSplitCompression GadgetPowers
open scoped Matrix Kronecker ComplexOrder BigOperators
abbrev Emb := Matrix PairIndex ColorIndex ℂ

def raw (t : ColorIndex → ColorIndex → ColorIndex → ZRoot3) : Emb :=
  fun x j => (interpret (t x.1 x.2 j) : ℂ)
def five : ℂ := (Real.sqrt 5 : ℝ)
def sym : Emb := (2*five)⁻¹ • raw D

private def innerTable (s t : ColorIndex → ColorIndex → ColorIndex → ZRoot3) (b d : ColorIndex) :=
  sum8 fun u => sum8 fun v => ZRoot3.mul (s u v b) (t u v d)

private theorem dd : ∀ b d, innerTable D D b d = if b=d then (20,0) else (0,0) := by decide +kernel
private theorem fd : ∀ b d, innerTable G D b d = (0,0) := by decide +kernel
private theorem outerD : ∀ a b c d, ZRoot3.scale 6 (D2Table a b c d) = Q3 a b c d := by decide +kernel
private theorem outerF : ∀ a b c d, ZRoot3.scale 10 (FTable a b c d) = Q4 a b c d := by decide +kernel

private theorem inner_raw (s t : ColorIndex → ColorIndex → ColorIndex → ZRoot3) (b d : ColorIndex) :
    ((raw s).conjTranspose * raw t) b d = (interpret (innerTable s t b d) : ℂ) := by
  simp [raw,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,innerTable,
    interpret_sum8_finset,interpret_mul]

private theorem split_raw : split = (2*SplittingChannel.sqrtThree)⁻¹ • raw G := by
  ext u b; simp [split,raw,div_eq_inv_mul]

private theorem five_star : star five = five := by simp [five]
private theorem five_sq : five*five=5 := by
  rw [five,←Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num : (0 : ℝ)≤5)]
  norm_num

theorem embeddings :
    split.conjTranspose * split=1 ∧ sym.conjTranspose * sym=1 ∧ split.conjTranspose*sym=0 := by
  refine ⟨split_isometry,?_,?_⟩
  · simp only [sym,Matrix.conjTranspose_smul,star_inv₀,star_mul',five_star,star_ofNat,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    ext b d
    rw [Matrix.smul_apply,smul_eq_mul,inner_raw,dd]
    have h : (2*five)⁻¹*((2*five)⁻¹)=(20 : ℂ)⁻¹ := by
      rw [←mul_inv,show 2*five*(2*five)=20 by linear_combination 4*five_sq]
    rw [h]; split <;> simp_all [Matrix.one_apply,interpret]
  · rw [split_raw,sym,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul]
    ext b d
    simp [Matrix.smul_apply,inner_raw,fd,interpret]

private theorem outer_raw (t : ColorIndex → ColorIndex → ColorIndex → ZRoot3)
    (a b c d : ColorIndex) : (raw t*(raw t).conjTranspose) (a,b) (c,d) =
      (interpret (sum8 fun x => ZRoot3.mul (t a b x) (t c d x)) : ℂ) := by
  simp [raw,Matrix.mul_apply,Matrix.conjTranspose_apply,interpret_sum8_finset,interpret_mul]

theorem embedding_ranges : split*split.conjTranspose=Q 4 ∧ sym*sym.conjTranspose=Q 3 := by
  constructor
  · rw [split_raw,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [star_inv₀,star_mul',star_ofNat,SplittingChannel.sqrtThree_star,
      Matrix.smul_apply,smul_eq_mul,outer_raw]
    change _ * (interpret (F a b c d) : ℂ) = (((120 : ℝ)⁻¹*interpret (Q4 a b c d) : ℝ) : ℂ)
    rw [F_checked,←outerF,interpret_scale,←mul_inv,
      show 2*SplittingChannel.sqrtThree*(2*SplittingChannel.sqrtThree)=12 by linear_combination 4*SplittingChannel.sqrtThree_mul]
    push_cast; ring
  · rw [sym,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [star_inv₀,star_mul',star_ofNat,five_star,Matrix.smul_apply,smul_eq_mul,outer_raw]
    change _ * (interpret (D2 a b c d) : ℂ) = (((120 : ℝ)⁻¹*interpret (Q3 a b c d) : ℝ) : ℂ)
    rw [D2_checked,←outerD,interpret_scale,←mul_inv,show 2*five*(2*five)=20 by linear_combination 4*five_sq]
    push_cast; ring

private theorem cross_back : sym.conjTranspose*split=0 := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose embeddings.2.2

def sign (plus : Bool) : ℂ := if plus then 1 else -1
def column (plus : Bool) : Emb := split + sign plus • sym
def rho (plus : Bool) : Pair := (1/16 : ℂ) • (column plus*(column plus).conjTranspose)
def observable : Pair := split*sym.conjTranspose + sym*split.conjTranspose

private theorem column_gram (plus : Bool) : (column plus).conjTranspose*column plus = 2 := by
  cases plus <;> simp [column,sign,Matrix.add_mul,Matrix.mul_add,embeddings.1,embeddings.2.1,
    embeddings.2.2,cross_back,Matrix.conjTranspose_add,two_smul,one_add_one_eq_two]

theorem density_positive (plus : Bool) : (rho plus).PosSemidef := by
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num [Complex.le_def] : (0 : ℂ)≤1/16)

theorem density_trace (plus : Bool) : (rho plus).trace=1 := by
  rw [rho,Matrix.trace_smul,Matrix.trace_mul_comm,column_gram]
  norm_num [Matrix.trace,smul_eq_mul,Fin.sum_univ_eight,Matrix.ofNat_apply]

theorem observable_action (plus : Bool) : observable*column plus = sign plus • column plus := by
  cases plus <;> simp [observable,column,sign,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,
    embeddings.1,embeddings.2.1,embeddings.2.2,cross_back,add_comm]

theorem expectation (plus : Bool) : ((rho plus)*observable).trace = sign plus := by
  rw [Matrix.trace_mul_comm,rho,Matrix.mul_smul,←Matrix.mul_assoc,observable_action,Matrix.smul_mul,
    smul_comm,←rho,Matrix.trace_smul,density_trace,smul_eq_mul,mul_one]

theorem octet_support (plus : Bool) : (Q 3+Q 4)*rho plus=rho plus := by
  have hc : (Q 3+Q 4)*column plus=column plus := by
    rw [←embedding_ranges.1,←embedding_ranges.2]
    simp [column,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc,
      embeddings.1,embeddings.2.1,embeddings.2.2,cross_back,add_comm]
  rw [rho,Matrix.mul_smul,←Matrix.mul_assoc,hc]

private theorem D_invariant : ∀ e a b c : ColorIndex, sum8 (fun x =>
    ZRoot3.add (ZRoot3.mul (G e a x) (D x b c))
      (ZRoot3.add (ZRoot3.mul (G e b x) (D a x c)) (ZRoot3.mul (G e c x) (D a b x)))) =
      (0,0) := by decide +kernel

theorem sym_intertwines (e : ColorIndex) : (left e+right e)*sym = sym*T e := by
  rw [sym,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  ext ⟨a,b⟩ c
  rw [Matrix.add_mul]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,left,right,Matrix.one_apply,ite_mul,mul_ite,raw]
  have h := congrArg (fun u => (interpret u : ℂ)) (D_invariant e a b c)
  simp only [interpret_sum8_finset,interpret_add,interpret_mul,Complex.ofReal_sum,
    Complex.ofReal_add,Complex.ofReal_mul,Finset.sum_add_distrib] at h
  have hh (i j k : ColorIndex) : T i j k = (-Complex.I/2)*(interpret (G i j k) : ℂ) := by
    change AdjointColor.adjointMatrix i j k = _
    rw [AdjointColor.adjointMatrix_eq]; ring
  simp only [hh]
  conv_rhs => simp only [AdjointColor.real_G_swap_last e c _,Complex.ofReal_neg]
  let z := -Complex.I/2
  change (∑ x, z*_*_) + (∑ x, z*_*_) = ∑ x, _*(z*(-_))
  simp_rw [mul_assoc z,show ∀ x y : ℂ, x*(z*(-y)) = -(z*(y*x)) by intros; ring,
    Finset.sum_neg_distrib,←Finset.mul_sum]
  rw [←mul_add,←mul_neg]
  apply congrArg (z*·)
  rw [eq_neg_iff_add_eq_zero]
  simpa [interpret,add_assoc] using h

private theorem total_hermitian (e : ColorIndex) : (left e+right e).conjTranspose=left e+right e := by
  simp only [left,right,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,AdjointColor.adjoint_hermitian_matrix]

private theorem outer_invariant (e : ColorIndex) (U W : Emb)
    (hu : (left e+right e)*U=U*T e) (hw : (left e+right e)*W=W*T e) :
    (left e+right e)*(U*W.conjTranspose)=(U*W.conjTranspose)*(left e+right e) := by
  have ha := congrArg Matrix.conjTranspose hw
  simp only [Matrix.conjTranspose_mul,total_hermitian,AdjointColor.adjoint_hermitian_matrix] at ha
  rw [←Matrix.mul_assoc, hu, Matrix.mul_assoc,←ha,Matrix.mul_assoc]

theorem covariance (e : ColorIndex) (plus : Bool) :
    (left e+right e)*rho plus = rho plus*(left e+right e) ∧
    (left e+right e)*observable = observable*(left e+right e) := by
  have hc : (left e+right e)*column plus = column plus*T e := by
    rw [column,Matrix.mul_add (left e+right e),Matrix.add_mul _ _ (T e),Matrix.mul_smul,Matrix.smul_mul,
      split_intertwines,sym_intertwines]
  constructor
  · rw [rho,Matrix.mul_smul,Matrix.smul_mul,outer_invariant e _ _ hc hc]
  · rw [observable,Matrix.mul_add (left e+right e),Matrix.add_mul _ _ (left e+right e),outer_invariant e _ _ (split_intertwines e) (sym_intertwines e),
      outer_invariant e _ _ (sym_intertwines e) (split_intertwines e)]

theorem equal_sector_weights (j : Fin 5) (plus : Bool) :
    (Q j * rho plus).trace = if j=3 ∨ j=4 then 1/2 else 0 := by
  have h := octet_support plus
  by_cases h3 : j=3
  · subst j
    rw [←embedding_ranges.2,rho,Matrix.mul_smul,Matrix.trace_smul]
    suffices h : (sym * sym.conjTranspose * (column plus * (column plus).conjTranspose)).trace=8 by
      rw [h]; norm_num
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
    cases plus <;> simp [column,sign,Matrix.mul_add,Matrix.add_mul,Matrix.conjTranspose_add,
      ←Matrix.mul_assoc,embeddings.2.1,embeddings.2.2,cross_back,Matrix.trace,Fin.sum_univ_eight]
  · by_cases h4 : j=4
    · subst j
      rw [←embedding_ranges.1,rho,Matrix.mul_smul,Matrix.trace_smul]
      suffices h : (split * split.conjTranspose * (column plus * (column plus).conjTranspose)).trace=8 by
        rw [h]; norm_num
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
      cases plus <;> simp [column,sign,Matrix.mul_add,Matrix.add_mul,Matrix.conjTranspose_add,
        ←Matrix.mul_assoc,embeddings.1,embeddings.2.2,cross_back,Matrix.trace,Fin.sum_univ_eight]
    · conv_lhs => rw [←h,←Matrix.mul_assoc,Matrix.mul_add,Q_mul,Q_mul]
      simp [h3,h4]

#print axioms covariance
#print axioms equal_sector_weights
#print axioms expectation

end Color.OctetMultiplicity
