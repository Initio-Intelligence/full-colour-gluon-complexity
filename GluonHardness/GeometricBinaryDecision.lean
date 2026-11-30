import GluonHardness.GeometricBinaryQueries
import GluonHardness.GeometricMedianDecision

noncomputable section
namespace GeometricHamiltonian.BinaryReduction
open Finset Polynomial Labels SourceCountingReduction RationalInterpolationRuntime ActualWeightedThreshold
open Color.EncodedCurrentDenominatorSemantics
variable {m : ℕ} (G : Labels m)

@[simp] theorem integerNode_cast (i : ℕ) : (integerNode i:ℚ)=node i := by simp [integerNode,node]

private theorem inode_injective : Function.Injective integerNode := by
  intro i j h
  exact node_injective (by simpa only [integerNode_cast] using congrArg (fun z : ℤ => (z:ℚ)) h)

theorem interpolation_weight {i M : ℕ} (hi : i<M+1) :
    (((List.range (M+1)).map (fun j => if integerNode j=integerNode i then (1:ℚ)
      else (-1-node j)/(node i-node j))).prod)=weight M i := by
  rw [←List.prod_toFinset _ List.nodup_range,List.toFinset_range,weight,Lagrange.basis,eval_prod]
  rw [←Finset.prod_erase_mul _ _ (mem_range.mpr hi)]
  simp only [ite_true,mul_one]
  apply prod_congr rfl
  intro j hj
  rw [if_neg (inode_injective.ne (mem_erase.mp hj).1)]
  simp [Lagrange.basisDivisor,div_eq_mul_inv,mul_comm]

def reply (a : List Fraction) (i : ℕ) := value (a.getD i (0,1))

private theorem sample_valid (g : Graph) (a : List Fraction) (i : ℕ) (hv : (a.getD i (0,1)).2≠0) :
    (sample g a i).2.2≠0 := mul_ne_zero (denom_valid g (integerNode i)) hv

theorem interpolant (a : List Fraction) (valid : ∀ i<m.choose 2+1,(a.getD i (0,1)).2≠0) :
    let ss := (List.range (m.choose 2+1)).map (sample (encode G) a)
    value (RationalInterpolationRuntime.interpolate (-1) ss)=∑ i∈range (m.choose 2+1),
      (G.denominator (step m)).eval (node i)*reply a i*weight (m.choose 2) i := by
  dsimp only
  have hd s (hs : s∈(List.range (m.choose 2+1)).map (sample (encode G) a)) : s.2.2≠0 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact sample_valid _ _ _ (valid _ (List.mem_range.mp hi))
  rw [interpolate_formula _ _ hd]
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_congr rfl
  intro i hi
  change value (GaussianRecoveryRuntime.mulFraction _ _)*_ = _
  rw [GaussianRecoveryRuntime.mulFraction_value,denom_correct,integerNode_cast]
  congr 1
  simpa only [sample,integerNode_cast,Int.cast_neg,Int.cast_one] using
    interpolation_weight (mem_range.mp hi)

theorem output (hm : 3≤m) (a : List Fraction) (hv : ∀ i<m.choose 2+1,(a.getD i (0,1)).2≠0) :
    (recovered (encode G) a).2≠0 ∧ value (recovered (encode G) a)=G.reconstruct (reply a) := by
  let ss := (List.range (m.choose 2+1)).map (sample (encode G) a)
  let x := RationalInterpolationRuntime.interpolate (-1) ss
  let d := denom (encode G) (-1)
  have hx : x.2≠0 := by
    apply interpolate_den_ne_zero; intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact sample_valid _ _ _ (hv _ (List.mem_range.mp hi))
  obtain ⟨ht,_,_,_⟩ := parameters m hm
  have hf : (G.denominator (step m)).eval (-1)≠0 := by
    exact abs_pos.mp ((pow_pos ht _).trans_le (G.denominator_bounds hm (i:=0) (by omega)).2)
  have hy : value d=(G.denominator (step m)).eval (-1) := by simpa [d] using denom_correct G (-1)
  have hd₁ : d.1≠0 := by intro h; apply hf; rw [←hy,value,h]; simp
  have hd₂ := denom_valid (encode G) (-1)
  have DD : D m≠0 := by unfold D; positivity
  simp only [recovered,length_encode]
  change x.2*d.1*D m^m≠0 ∧ value (x.1*d.2,x.2*d.1*D m^m)=_
  refine ⟨mul_ne_zero (mul_ne_zero hx hd₁) (pow_ne_zero _ DD),?_⟩
  calc
    _ = step m^m * value x / value d := by
      simp [value,step,D,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
    _ = _ := by rw [hy]; unfold reconstruct; rw [show value x=_ from interpolant G a hv]

theorem verdict_compare (hm : 3≤m) (a : List Fraction) (hv : ∀ i<m.choose 2+1,(a.getD i (0,1)).2≠0) :
    verdict (encode G) a=true ↔ Labels.eta m/2<G.reconstruct (reply a) := by
  obtain ⟨h₁,h₂⟩ := output G hm a hv
  have hm' : m≠0 := by omega
  have hη : value (1,2*((m:ℤ)^2)^m)=eta m/2 := by simp [Labels.eta,value,div_eq_mul_inv,mul_comm]
  rw [verdict,length_encode,Bool.not_eq_true',Bool.eq_false_iff]
  have hb : ((1,2*((m:ℤ)^2)^m):Fraction).2≠0 := by simp [hm']
  have hcomp := lessEqual_correct _ _ h₁ hb
  change (¬ lessEqual _ _ = true) ↔ _
  rw [hcomp,h₂,hη,not_le]

theorem verdict_correct (hm : 3≤m) (a : List Fraction) (hv : ∀ i<m.choose 2+1,(a.getD i (0,1)).2≠0)
    (ha : ∀ i<m.choose 2+1,G.relative (reply a i) i) :
    verdict (encode G) a=true ↔ G.hamiltonian :=
  (verdict_compare G hm a hv).trans (G.relative_decision hm (reply a) ha).symm

theorem run_correct (hm : 3≤m) (oracle : Query → Fraction)
    (hv : ∀ i<m.choose 2+1,(oracle (query (encode G) i)).2≠0)
    (ha : ∀ i<m.choose 2+1,G.relative (value (oracle (query (encode G) i))) i) :
    run oracle (encode G)=true ↔ G.hamiltonian := by
  unfold run
  rw [length_encode]
  apply verdict_correct G hm
  · intro i hi; simpa [List.getD_eq_getElem?_getD,hi] using hv i hi
  · intro i hi; simpa [reply,List.getD_eq_getElem?_getD,hi] using ha i hi

end GeometricHamiltonian.BinaryReduction
