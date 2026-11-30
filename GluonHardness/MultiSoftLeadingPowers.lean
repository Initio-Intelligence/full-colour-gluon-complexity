import GluonHardness.MultiSoftPolynomial

/-! Explicit diagonal leading powers of the actual channel polynomials. -/
noncomputable section
namespace Color.MultiSoftLeadingPowers
open FourGluonSeed MultiSoftRecoil MultiSoftPolynomial Polynomial
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev inrEmbedding (m : ℕ) : Fin m ↪ Fin 4 ⊕ Fin m := ⟨Sum.inr,Sum.inr_injective⟩

def softSet {m : ℕ} (I : Finset (Fin m)) : Finset (Fin 4 ⊕ Fin m) := I.map (inrEmbedding m)

def softPoly {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (μ : Fin 4) : ℝ[X] :=
  ∑ i ∈ I, C (q i μ)*(Polynomial.X : ℝ[X])^(i.val+1)

/-- Division by the earliest energy monomial is literal polynomial exponent subtraction. -/
def softTail {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m) (μ : Fin 4) : ℝ[X] :=
  ∑ i ∈ I, C (q i μ)*(Polynomial.X : ℝ[X])^(i.val-a.val)

theorem polyDot_comm (P Q : Poly4) : polyDot P Q=polyDot Q P := by simp only [polyDot]; ring

theorem polyDot_add_left (P Q R : Poly4) : polyDot (P+Q) R=polyDot P R+polyDot Q R := by
  simp only [polyDot,Pi.add_apply]; ring

theorem polyDot_add_right (P Q R : Poly4) : polyDot P (Q+R)=polyDot P Q+polyDot P R := by
  simp only [polyDot,Pi.add_apply]; ring

theorem polyDot_smul_left (P Q : Poly4) (a : ℝ[X]) : polyDot (a • P) Q=a*polyDot P Q := by
  simp only [polyDot,Pi.smul_apply,smul_eq_mul]; ring

theorem polyDot_smul_right (P Q : Poly4) (a : ℝ[X]) : polyDot P (a • Q)=a*polyDot P Q := by
  simp only [polyDot,Pi.smul_apply,smul_eq_mul]; ring

theorem polyDot_const (P Q : R4) : polyDot (fun μ => C (P μ)) (fun μ => C (Q μ))=C (dot P Q) := by
  simp only [polyDot,dot,map_sub,map_mul]

theorem softPoly_factor {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m)
    (ha : ∀ i ∈ I, a ≤ i) : softPoly q I = (Polynomial.X : ℝ[X])^(a.val+1) • softTail q I a := by
  funext μ
  simp only [softPoly,softTail,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : i.val+1=(a.val+1)+(i.val-a.val) := by have hh:=ha i hi; omega
  rw [he,pow_add]
  ring

theorem softTail_zero {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin m)
    (ha : a ∈ I) (hmin : ∀ i ∈ I, a ≤ i) (μ : Fin 4) :
    (softTail q I a μ).eval 0=q a μ := by
  simp only [softTail,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i hi hia
    have hd : i.val-a.val ≠ 0 := by
      have hh := hmin i hi
      have he : i.val ≠ a.val := fun h => hia (Fin.ext h)
      omega
    simp [zero_pow hd]
  · exact fun h => (h ha).elim

theorem softPoly_split {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m))
    (a b : Fin m) (ha : a ∈ I) (hmin : ∀ i ∈ I.erase a, b ≤ i) :
    softPoly q I = (Polynomial.X : ℝ[X])^(a.val+1) • (fun μ => C (q a μ)) +
      (Polynomial.X : ℝ[X])^(b.val+1) • softTail q (I.erase a) b := by
  rw [← softPoly_factor q (I.erase a) b hmin]
  funext μ
  simp only [softPoly,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem ha]
  simp only [Finset.sdiff_singleton_eq_erase]
  ring

theorem channel_softPoly {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) :
    channelNumerator q (softSet I) = (recoilPoly q)^2 * polyDot (softPoly q I) (softPoly q I) := by
  have he : (fun μ => ∑ i ∈ softSet I, momentumNumerator q i μ) = recoilPoly q • softPoly q I := by
    funext μ
    simp only [softSet,Finset.sum_map,inrEmbedding,momentumNumerator,softPoly,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change recoilPoly q * C (q i μ) * Polynomial.X^(i.val+1) =
      recoilPoly q * (C (q i μ) * Polynomial.X^(i.val+1))
    ring
  rw [channelNumerator,he,polyDot_smul_left,polyDot_smul_right]
  ring

theorem channel_oneHardPoly {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a : Fin 4) :
    channelNumerator q (insert (.inl a) (softSet I)) =
      polyDot (momentumNumerator q (.inl a)+recoilPoly q • softPoly q I)
        (momentumNumerator q (.inl a)+recoilPoly q • softPoly q I) := by
  have hn : Sum.inl a ∉ softSet I := by simp [softSet]
  have he : (fun μ => ∑ i ∈ insert (.inl a) (softSet I), momentumNumerator q i μ) =
      momentumNumerator q (.inl a)+recoilPoly q • softPoly q I := by
    funext μ
    change (∑ i ∈ insert (.inl a) (softSet I), momentumNumerator q i μ) =
      momentumNumerator q (.inl a) μ + recoilPoly q*softPoly q I μ
    rw [Finset.sum_insert hn]
    congr 1
    simp only [softSet,Finset.sum_map,inrEmbedding,momentumNumerator,softPoly,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change recoilPoly q * C (q i μ) * Polynomial.X^(i.val+1) =
      recoilPoly q * (C (q i μ) * Polynomial.X^(i.val+1))
    ring
  rw [channelNumerator,he]

/-- Exact nullness is a polynomial identity after clearing the recoil denominator. -/
theorem hardNumerator_null {m : ℕ} (q : Fin m → R4) (a : Fin 4) :
    polyDot (momentumNumerator q (.inl a)) (momentumNumerator q (.inl a))=0 := by
  have htwo : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat C 2
  fin_cases a
  all_goals norm_num [polyDot,momentumNumerator,firstNumerator,secondNumerator,recoilPoly,ell,momentum,htwo]
  all_goals ring


def pureUnit {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (a b : Fin m) : ℝ[X] :=
  (recoilPoly q)^2 * (2*polyDot (fun μ => C (q a μ)) (softTail q (I.erase a) b) +
    (Polynomial.X : ℝ[X])^(b.val-a.val)*polyDot (softTail q (I.erase a) b) (softTail q (I.erase a) b))

/-- The earliest two soft legs supply the exact pure-soft propagator monomial. -/
theorem pure_channel_factor {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m))
    (a b : Fin m) (ha : a ∈ I) (hab : a < b)
    (hb : ∀ i ∈ I.erase a, b ≤ i) (hq : dot (q a) (q a)=0) :
    channelNumerator q (softSet I) = (Polynomial.X : ℝ[X])^(a.val+b.val+2)*pureUnit q I a b := by
  have hn : polyDot (fun μ => C (q a μ)) (fun μ => C (q a μ))=0 := by
    rw [polyDot_const,hq,map_zero]
  have he1 : (Polynomial.X : ℝ[X])^(a.val+1)*Polynomial.X^(b.val+1) = Polynomial.X^(a.val+b.val+2) := by
    rw [← pow_add]
    congr 1
    omega
  have he2 : (Polynomial.X : ℝ[X])^(b.val+1)*Polynomial.X^(b.val+1) =
      Polynomial.X^(a.val+b.val+2)*Polynomial.X^(b.val-a.val) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [channel_softPoly,softPoly_split q I a b ha hb]
  simp only [polyDot_add_left,polyDot_add_right,polyDot_smul_left,polyDot_smul_right,hn,mul_zero,zero_add]
  rw [polyDot_comm (softTail q (I.erase a) b) (fun μ => C (q a μ))]
  calc
    _ = (recoilPoly q)^2 * (2*((Polynomial.X : ℝ[X])^(a.val+1)*Polynomial.X^(b.val+1))*
      polyDot (fun μ => C (q a μ)) (softTail q (I.erase a) b) +
      (Polynomial.X^(b.val+1)*Polynomial.X^(b.val+1))*polyDot (softTail q (I.erase a) b) (softTail q (I.erase a) b)) := by ring
    _ = _ := by rw [he1,he2]; unfold pureUnit; ring

theorem pureUnit_zero {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m))
    (a b : Fin m) (hab : a < b) (hbI : b ∈ I.erase a)
    (hb : ∀ i ∈ I.erase a, b ≤ i) :
    (pureUnit q I a b).eval 0=32*dot (q a) (q b) := by
  have hn : b.val-a.val ≠ 0 := by omega
  simp only [pureUnit,eval_mul,eval_pow,recoilPoly_zero,eval_add,eval_ofNat,polyDot_eval,
    eval_C,softTail_zero q (I.erase a) b hbI hb,eval_X,zero_pow hn,zero_mul,add_zero]
  ring

def oneUnit {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m)) (h : Fin 4) (a : Fin m) : ℝ[X] :=
  2*recoilPoly q*polyDot (momentumNumerator q (.inl h)) (softTail q I a) +
    (recoilPoly q)^2*(Polynomial.X : ℝ[X])^(a.val+1)*polyDot (softTail q I a) (softTail q I a)

/-- Exact hard nullness leaves precisely the earliest soft energy factor. -/
theorem one_channel_factor {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m))
    (h : Fin 4) (a : Fin m) (ha : ∀ i ∈ I, a ≤ i) :
    channelNumerator q (insert (.inl h) (softSet I)) =
      (Polynomial.X : ℝ[X])^(a.val+1)*oneUnit q I h a := by
  rw [channel_oneHardPoly,softPoly_factor q I a ha]
  simp only [polyDot_add_left,polyDot_add_right,polyDot_smul_left,polyDot_smul_right,
    hardNumerator_null,zero_add]
  rw [polyDot_comm (softTail q I a) (momentumNumerator q (.inl h))]
  unfold oneUnit
  ring

theorem hardNumerator_zero {m : ℕ} (q : Fin m → R4) (h : Fin 4) (μ : Fin 4) :
    (momentumNumerator q (.inl h) μ).eval 0 = 4*momentum h μ := by
  have hh := momentumNumerator_eval q 0 (by
    rw [diagonalEnergy_zero]
    norm_num [totalOutgoing,base,ell,dot]) (.inl h) μ
  simpa only [diagonalEnergy_zero,recoilPoly_zero,seed_at_zero] using hh

theorem oneUnit_zero {m : ℕ} (q : Fin m → R4) (I : Finset (Fin m))
    (h : Fin 4) (a : Fin m) (haI : a ∈ I) (ha : ∀ i ∈ I, a ≤ i) :
    (oneUnit q I h a).eval 0=32*dot (momentum h) (q a) := by
  simp only [oneUnit,eval_add,eval_mul,eval_pow,recoilPoly_zero,eval_ofNat,polyDot_eval,
    hardNumerator_zero,softTail_zero q I a haI ha,eval_X,zero_pow (by omega : a.val+1 ≠ 0),mul_zero,zero_mul,add_zero]
  simp only [dot]
  ring


/-- Cleared momentum conservation holds identically as a polynomial. -/
theorem momentumNumerator_sum {m : ℕ} (q : Fin m → R4) (μ : Fin 4) :
    (∑ i, momentumNumerator q i μ)=0 := by
  rw [Fintype.sum_sum_type]
  have hh : (∑ i : Fin 4, momentumNumerator q (.inl i) μ) =
      -firstNumerator q μ-secondNumerator q μ+recoilPoly q*C (base μ) := by
    have htwo : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat C 2
    simp only [Fin.sum_univ_four,momentumNumerator]
    norm_num [show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 0 by decide,show (3 : Fin 4) ≠ 1 by decide]
    fin_cases μ <;> norm_num [momentum,base,htwo] <;> ring
  rw [hh,secondNumerator]
  simp only [momentumNumerator,mul_assoc,← Finset.mul_sum]
  unfold outgoingPoly
  ring

/-- Complementary channel numerators coincide as actual polynomials. -/
theorem channel_complement {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) :
    channelNumerator q Aᶜ=channelNumerator q A := by
  have he : (fun μ => ∑ i ∈ Aᶜ, momentumNumerator q i μ) = -(fun μ => ∑ i ∈ A, momentumNumerator q i μ) := by
    funext μ
    have hh := Finset.sum_add_sum_compl A (fun i => momentumNumerator q i μ)
    rw [momentumNumerator_sum] at hh
    exact eq_neg_of_add_eq_zero_right hh
  rw [channelNumerator,he]
  simp only [channelNumerator,polyDot,Pi.neg_apply]
  ring

abbrev inlEmbedding (m : ℕ) : Fin 4 ↪ Fin 4 ⊕ Fin m := ⟨Sum.inl,Sum.inl_injective⟩

def hardSet {m : ℕ} (J : Finset (Fin 4)) : Finset (Fin 4 ⊕ Fin m) := J.map (inlEmbedding m)

def hardPart {m : ℕ} (A : Finset (Fin 4 ⊕ Fin m)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => Sum.inl i ∈ A)

def softPart {m : ℕ} (A : Finset (Fin 4 ⊕ Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => Sum.inr i ∈ A)

theorem parts_union {m : ℕ} (A : Finset (Fin 4 ⊕ Fin m)) :
    hardSet (hardPart A) ∪ softSet (softPart A) = A := by
  ext i
  cases i <;> simp [hardSet,softSet,hardPart,softPart]

theorem parts_disjoint {m : ℕ} (J : Finset (Fin 4)) (I : Finset (Fin m)) :
    Disjoint (hardSet (m:=m) J) (softSet I) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  cases i <;> simp_all [hardSet,softSet]

theorem channel_zero {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m)) :
    (channelNumerator q A).eval 0=16*dot (∑ i ∈ hardPart A, momentum i) (∑ i ∈ hardPart A, momentum i) := by
  have hR : dot (totalOutgoing q (diagonalEnergy 0)) ell ≠ 0 := by
    rw [diagonalEnergy_zero]
    norm_num [totalOutgoing,base,ell,dot]
  rw [channelNumerator_eval q A 0 hR,recoilPoly_zero,diagonalEnergy_zero]
  have he : (∑ i ∈ A, momenta q 0 i) = ∑ i ∈ hardPart A, momentum i := by
    conv_lhs => rw [← parts_union A]
    rw [Finset.sum_union (parts_disjoint _ _)]
    simp only [hardSet,softSet,Finset.sum_map,inlEmbedding,inrEmbedding,Function.Embedding.coeFn_mk,seed_at_zero,soft_at_zero,
      Finset.sum_const_zero,add_zero]
  rw [he]
  norm_num

theorem channel_pure_of_parts {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m))
    (hA : hardPart A=∅) : channelNumerator q A=channelNumerator q (softSet (softPart A)) := by
  have he := parts_union A
  simp only [hA,hardSet,Finset.map_empty,Finset.empty_union] at he
  rw [he]

theorem channel_one_of_parts {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m))
    (h : Fin 4) (hA : hardPart A={h}) :
    channelNumerator q A=channelNumerator q (insert (.inl h) (softSet (softPart A))) := by
  have he := parts_union A
  simp only [hA,hardSet,Finset.map_singleton,inlEmbedding,Function.Embedding.coeFn_mk,
    Finset.singleton_union] at he
  rw [he]

/-- Mixed hard subsets are units whenever the explicit baseline hard invariant is nonzero. -/
theorem mixed_channel_unit {m : ℕ} (q : Fin m → R4) (A : Finset (Fin 4 ⊕ Fin m))
    (hA : dot (∑ i ∈ hardPart A, momentum i) (∑ i ∈ hardPart A, momentum i) ≠ 0) :
    (channelNumerator q A).eval 0 ≠ 0 := by
  rw [channel_zero]
  exact mul_ne_zero (by norm_num) hA

#print axioms softPoly_factor
#print axioms softTail_zero
#print axioms hardNumerator_null
#print axioms pure_channel_factor
#print axioms pureUnit_zero
#print axioms one_channel_factor
#print axioms oneUnit_zero
#print axioms channel_complement
#print axioms channel_zero
#print axioms mixed_channel_unit
end Color.MultiSoftLeadingPowers
