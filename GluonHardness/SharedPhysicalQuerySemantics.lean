import GluonHardness.SharedPhysicalQuery
import GluonHardness.RationalRecoilBridge
import GluonHardness.MultiSoftPolynomial

/-! Real semantics of the portable integer recoil compiler's arithmetic core. -/
noncomputable section
namespace Color.SharedPhysicalQuerySemantics
open FourGluonSeed MultiSoftRecoil SharedPhysicalQuery TreeSoftRecoil TreeAmplitudeModel

def realVec (v : Vec4) : R4 := ![(v.1 : ℝ),(v.2.1 : ℝ),(v.2.2.1 : ℝ),(v.2.2.2 : ℝ)]
def decode (q : Int × List Vec4) : List R4 := q.2.map (fun v => (q.1 : ℝ)⁻¹ • realVec v)

@[simp] theorem realVec_add (u v : Vec4) : realVec (SharedPhysicalQuery.add u v)=realVec u+realVec v := by
  funext μ
  fin_cases μ <;> simp [realVec,SharedPhysicalQuery.add,Matrix.cons_val_two,Matrix.cons_val_three]
@[simp] theorem realVec_neg (v : Vec4) : realVec (SharedPhysicalQuery.neg v) = -realVec v := by
  funext μ
  fin_cases μ <;> simp [realVec,SharedPhysicalQuery.neg,Matrix.cons_val_two,Matrix.cons_val_three]
@[simp] theorem realVec_scale (a : Int) (v : Vec4) : realVec (scale a v)=(a : ℝ) • realVec v := by
  funext μ
  fin_cases μ <;> simp [realVec,scale,Matrix.cons_val_two,Matrix.cons_val_three]

theorem realVec_norm (Q : Vec4) : dot (realVec Q) (realVec Q)=(normSq Q : ℝ) := by
  simp [realVec,dot,normSq,Matrix.cons_val_two,Matrix.cons_val_three]

theorem realVec_reference (Q : Vec4) : 2*dot (realVec Q) ell=(2*(Q.1-Q.2.2.1) : Int) := by
  simp [realVec,dot,ell,Matrix.cons_val_two,Matrix.cons_val_three]

theorem realVec_ell : realVec (1,0,1,0)=ell := by
  funext μ
  fin_cases μ <;> norm_num [realVec,ell,Matrix.cons_val_two,Matrix.cons_val_three]

theorem incomingFirst_integer (D : Int) (Q : Vec4) (hD : D≠0) (hR : 2*(Q.1-Q.2.2.1)≠0) :
    incomingFirst ((D : ℝ)⁻¹ • realVec Q)=
      ((D*(2*(Q.1-Q.2.2.1)) : Int) : ℝ)⁻¹ • realVec (scale (normSq Q) (1,0,1,0)) := by
  have hd : (D : ℝ)≠0 := by exact_mod_cast hD
  have hr : ((2*(Q.1-Q.2.2.1) : Int) : ℝ)≠0 := by exact_mod_cast hR
  rw [incomingFirst,dot_smul_left,dot_smul_right,realVec_norm,dot_smul_left,
    realVec_scale,realVec_ell,smul_smul]
  have he := realVec_reference Q
  congr 1
  rw [show 2*((D : ℝ)⁻¹*dot (realVec Q) ell)=(D : ℝ)⁻¹*((2*(Q.1-Q.2.2.1) : Int) : ℝ) by
    linear_combination (D : ℝ)⁻¹*he,Int.cast_mul]
  have hdiff : ((Q.1-Q.2.2.1 : Int) : ℝ) ≠ 0 := by
    have hh : Q.1-Q.2.2.1 ≠ 0 := by intro hz; simp [hz] at hR
    exact_mod_cast hh
  field_simp [hd,hr,hdiff]
  push_cast
  ring

theorem fromParts_decode (D : Int) (Q : Vec4) (soft : List Vec4)
    (hD : D≠0) (hR : 2*(Q.1-Q.2.2.1)≠0) :
    decode (fromParts D Q soft)=
      [-incomingFirst ((D : ℝ)⁻¹ • realVec Q),-incomingSecond ((D : ℝ)⁻¹ • realVec Q),
        momentum 2,momentum 3] ++ soft.map (fun v => (D : ℝ)⁻¹ • realVec v) := by
  have hd : (D : ℝ)≠0 := by exact_mod_cast hD
  have hr : ((2*(Q.1-Q.2.2.1) : Int) : ℝ)≠0 := by exact_mod_cast hR
  have hc : (((D*(2*(Q.1-Q.2.2.1)) : Int) : ℝ)⁻¹)*((2*(Q.1-Q.2.2.1) : Int) : ℝ)=(D : ℝ)⁻¹ := by
    rw [Int.cast_mul,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ hr,one_mul]
  have hs (v : Vec4) : (((D*(2*(Q.1-Q.2.2.1)) : Int) : ℝ)⁻¹) •
      realVec (scale (2*(Q.1-Q.2.2.1)) v)=(D : ℝ)⁻¹ • realVec v := by
    rw [realVec_scale,smul_smul,hc]
  have hn : (((D*(2*(Q.1-Q.2.2.1)) : Int) : ℝ))≠0 := by exact_mod_cast mul_ne_zero hD hR
  have fixed2 (d : Int) (hd : (d : ℝ) ≠ 0) : (d : ℝ)⁻¹ • realVec (d,d,0,0)=momentum 2 := by
    funext μ
    fin_cases μ <;> simp [realVec,momentum,Matrix.cons_val_two,Matrix.cons_val_three,hd]
  have fixed3 (d : Int) (hd : (d : ℝ) ≠ 0) : (d : ℝ)⁻¹ • realVec (d,-d,0,0)=momentum 3 := by
    funext μ
    fin_cases μ <;> simp [realVec,momentum,Matrix.cons_val_two,Matrix.cons_val_three,hd]
  have hp2 : (((D*(2*(Q.1-Q.2.2.1)) : Int) : ℝ)⁻¹) •
      realVec (D*(2*(Q.1-Q.2.2.1)),D*(2*(Q.1-Q.2.2.1)),0,0)=momentum 2 := fixed2 _ hn
  have hp3 : (((D*(2*(Q.1-Q.2.2.1)) : Int) : ℝ)⁻¹) •
      realVec (D*(2*(Q.1-Q.2.2.1)),-(D*(2*(Q.1-Q.2.2.1))),0,0)=momentum 3 := fixed3 _ hn
  simp only [decode,fromParts,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,realVec_neg,smul_neg,realVec_add,smul_add,hs,hp2,hp3]
  rw [← incomingFirst_integer D Q hD hR]
  simp only [incomingSecond,sub_eq_add_neg]
  congr 3
  abel

theorem positive_decode (q : Int × List Vec4) : decode (positiveDenominator q)=decode q := by
  unfold positiveDenominator
  split
  · simp only [decode,List.map_map,Function.comp_def,Int.cast_neg,inv_neg,realVec_neg,neg_smul,smul_neg,neg_neg]
  · rfl

theorem powTwo_real (n : Nat) : (powTwo n : ℝ)=(2 : ℝ)^n := by
  simp [powTwo,← List.prod_eq_foldl]

theorem soft_ofFn {m : Nat} (z : Fin m → Vec4) (k : Nat) :
    softNumerators k (List.ofFn z)=List.ofFn (fun i => scale (powTwo (k*(m-(i.val+1)))) (z i)) := by
  apply List.ext_getElem
  · simp [softNumerators]
  · intro i h1 h2
    simp [softNumerators,List.getElem_zipIdx]

theorem dyadic_scalar (m k i : Nat) (hi : i+1 ≤ m) :
    (4*(2 : ℝ)^(k*m))⁻¹*(2 : ℝ)^(k*(m-(i+1)))=((1/2 : ℝ)^k)^(i+1)*(4 : ℝ)⁻¹ := by
  have hp : (2 : ℝ)^(k*m)*((1/2 : ℝ)^k)^(i+1)=(2 : ℝ)^(k*(m-(i+1))) := by
    rw [← pow_mul,show k*m=k*(m-(i+1))+k*(i+1) by rw [← mul_add,Nat.sub_add_cancel hi],pow_add]
    rw [mul_assoc,← mul_pow]
    norm_num
  have hD : (4*(2 : ℝ)^(k*m))≠0 := by positivity
  apply mul_left_cancel₀ hD
  rw [← mul_assoc,mul_inv_cancel₀ hD,one_mul]
  nlinarith

def directions {m : Nat} (z : Fin m → Vec4) : Fin m → R4 := fun i => (4 : ℝ)⁻¹ • realVec (z i)

theorem soft_decode {m : Nat} (z : Fin m → Vec4) (k : Nat) :
    (softNumerators k (List.ofFn z)).map (fun v => ((4*powTwo (k*m) : Int) : ℝ)⁻¹ • realVec v)=
      List.ofFn (fun i => MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k) i • directions z i) := by
  rw [soft_ofFn,List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def,realVec_scale,smul_smul,directions,
    MultiSoftPolynomial.diagonalEnergy,Int.cast_mul,Int.cast_ofNat,powTwo_real]
  rw [dyadic_scalar m k i.val (by omega)]

theorem list_sum_apply (xs : List R4) (μ : Fin 4) : xs.sum μ=(xs.map (fun v => v μ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem list_smul_sum (a : ℝ) (xs : List R4) : a • xs.sum=(xs.map (fun v => a • v)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [smul_add,ih]

theorem outgoing_real (D : Int) (soft : List Vec4) :
    realVec (outgoingNumerator D soft)=(D : ℝ) • base+(soft.map realVec).sum := by
  funext μ
  fin_cases μ <;>
    simp [outgoingNumerator,realVec,sumInts,← List.sum_eq_foldl,base,list_sum_apply,
      List.map_map,Function.comp_def,Matrix.cons_val_two,Matrix.cons_val_three]; ring

theorem outgoing_decode {m : Nat} (z : Fin m → Vec4) (k : Nat) :
    ((4*powTwo (k*m) : Int) : ℝ)⁻¹ • realVec
      (outgoingNumerator (4*powTwo (k*m)) (softNumerators k (List.ofFn z)))=
      totalOutgoing (directions z) (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k)) := by
  have hD : (((4*powTwo (k*m) : Int) : ℝ))≠0 := by rw [Int.cast_mul,Int.cast_ofNat,powTwo_real]; positivity
  rw [outgoing_real,smul_add,smul_smul,inv_mul_cancel₀ hD,one_smul]
  rw [list_smul_sum,List.map_map]
  have hs := soft_decode z k
  simp only [Function.comp_def] at hs ⊢
  rw [hs,List.sum_ofFn]
  rfl

theorem fullMomenta_list {m : Nat} (q : Fin m → R4) (e : Fin m → ℝ) :
    List.ofFn (fullMomenta q e)=
      [-incomingFirst (totalOutgoing q e),-incomingSecond (totalOutgoing q e),momentum 2,momentum 3] ++
      List.ofFn (fun i => e i • q i) := by
  rw [List.ofFn_add]
  simp only [fullMomenta,Function.comp_apply,
    finSumFinEquiv_symm_apply_natAdd,momenta]
  congr 1

/-- The complete portable compiler decodes to the actual analytic dyadic recoil
    family, in precisely the same native leg order. -/
theorem compile_decode {m : Nat} (z : Fin m → Vec4) (k p : Nat)
    (hR : dot (totalOutgoing (directions z) (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k))) ell ≠ 0) :
    decode (compile ((k,List.ofFn z),p)).1 =
      List.ofFn (fullMomenta (directions z) (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k))) := by
  let D : Int := 4*powTwo (k*m)
  let soft := softNumerators k (List.ofFn z)
  let Q := outgoingNumerator D soft
  have hDreal : (D : ℝ)≠0 := by dsimp [D]; rw [Int.cast_mul,Int.cast_ofNat,powTwo_real]; positivity
  have hD : D≠0 := by exact_mod_cast hDreal
  have hQ : (D : ℝ)⁻¹ • realVec Q=
      totalOutgoing (directions z) (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k)) := outgoing_decode z k
  have hRi : 2*(Q.1-Q.2.2.1)≠0 := by
    intro hz
    have hh := realVec_reference Q
    rw [hz,Int.cast_zero] at hh
    apply hR
    rw [← hQ,dot_smul_left]
    have he : dot (realVec Q) ell=0 := by linarith
    rw [he,mul_zero]
  simp only [compile,positive_decode,raw,List.length_ofFn]
  change decode (fromParts D Q soft)=_
  rw [fromParts_decode D Q soft hD hRi,hQ]
  have hs := soft_decode z k
  change soft.map (fun v => (D : ℝ)⁻¹ • realVec v)=_ at hs
  rw [hs,fullMomenta_list]

/-- The serialized common denominator is strictly positive on the same
    recoil domain as the semantic equality. Fractions need not be reduced. -/
theorem compile_denominator_pos {m : Nat} (z : Fin m → Vec4) (k p : Nat)
    (hR : dot (totalOutgoing (directions z) (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k))) ell ≠ 0) :
    0 < (compile ((k,List.ofFn z),p)).1.1 := by
  let D : Int := 4*powTwo (k*m)
  let Q := outgoingNumerator D (softNumerators k (List.ofFn z))
  have hDreal : (D : ℝ)≠0 := by dsimp [D]; rw [Int.cast_mul,Int.cast_ofNat,powTwo_real]; positivity
  have hD : D≠0 := by exact_mod_cast hDreal
  have hQ : (D : ℝ)⁻¹ • realVec Q=
      totalOutgoing (directions z) (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k)) := outgoing_decode z k
  have hRi : 2*(Q.1-Q.2.2.1)≠0 := by
    intro hz
    have hh := realVec_reference Q
    rw [hz,Int.cast_zero] at hh
    apply hR
    rw [← hQ,dot_smul_left]
    have he : dot (realVec Q) ell=0 := by linarith
    rw [he,mul_zero]
  have hn := mul_ne_zero hD hRi
  change 0 < (positiveDenominator (raw k (List.ofFn z))).1
  have hd : (raw k (List.ofFn z)).1=D*(2*(Q.1-Q.2.2.1)) := by
    simp only [raw,List.length_ofFn,fromParts,D,Q]
  unfold positiveDenominator
  split <;> rw [hd] at * <;> omega

#print axioms compile_denominator_pos

#print axioms compile_decode
#print axioms soft_decode
#print axioms outgoing_decode
#print axioms incomingFirst_integer
#print axioms fromParts_decode
#print axioms positive_decode
end Color.SharedPhysicalQuerySemantics
