import GluonHardness.ActualMixerInterpolation
import GluonHardness.CountingMixerPolynomial

/-! Exact leading-coefficient semantics for the actual integer mixer decoder.
The sample-count identity is an explicit premise; no graph-fiber identity or
final #SAT consequence is inferred from this interpolation theorem. -/
namespace SourceCountingReduction.ActualMixerInterpolation
open RationalInterpolationRuntime IntegerCoefficientRuntime
open scoped BigOperators
set_option maxHeartbeats 1000000

 theorem node_value (i : Nat) : (node i : Rat)=CountingMixerPolynomial.node i := by
  simp [node,CountingMixerPolynomial.node,List.prod_replicate]

 theorem normalizer_pos (n i : Nat) : 0<normalizer n i := by
  simp only [normalizer,List.prod_replicate]
  positivity

 theorem normalizer_value (n i : Nat) : (normalizer n i : Rat)=(63 : Rat)^(4*(i+1)*n) := by
  simp [normalizer,List.prod_replicate]

 theorem node_injective : Function.Injective node := by
  intro i j hij
  apply CountingMixerPolynomial.node_injective
  simpa only [node_value] using congrArg (fun z : Int=>(z : Rat)) hij

 theorem samples_ofFn (x : Input) : samples x=List.ofFn (fun i : Fin (x.1+1)=>sample x.1 x.2 i.val) := by
  apply List.ext_getElem
  · simp [samples]
  · intro i hi hj
    simp only [samples,List.getElem_map,List.getElem_range,List.getElem_ofFn]

 theorem recover_valid (x : Input) : (recover x).2≠0 := by
  apply coefficient_den_ne_zero
  intro s hs
  rw [samples_ofFn] at hs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  exact ne_of_gt (normalizer_pos _ _)

 theorem sample_value (n : Nat) (counts : List Nat) (i : Nat) :
    value (sample n counts i).2=(counts.getD i 0 : Rat)/(63 : Rat)^(4*(i+1)*n) := by
  simp only [sample,value,Int.cast_natCast,normalizer_value]

 theorem recover_correct (n : Nat) (counts : List Nat) (P : Polynomial Rat)
    (hdegree : P.natDegree≤n)
    (hcounts : ∀i : Fin (n+1),(counts.getD i.val 0 : Rat)=
      (63 : Rat)^(4*(i.val+1)*n)*P.eval (CountingMixerPolynomial.node i.val)) :
    value (recover (n,counts))=P.coeff n := by
  have hinj : Function.Injective (fun i : Fin (n+1)=>sample n counts i.val) := by
    intro i j hij
    apply Fin.ext
    exact node_injective (congrArg Prod.fst hij)
  have hn : (samples (n,counts)).Nodup := by rw [samples_ofFn]; exact List.nodup_ofFn.mpr hinj
  have hx : ∀a∈samples (n,counts),∀b∈samples (n,counts),a.1=b.1 → a=b := by
    intro a ha b hb hab
    rw [samples_ofFn] at ha hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    have hij : i=j := Fin.ext (node_injective hab)
    subst j
    rfl
  have hd : ∀s∈samples (n,counts),s.2.2≠0 := by
    intro s hs
    rw [samples_ofFn] at hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact ne_of_gt (normalizer_pos _ _)
  have hdeg : P.degree<(samples (n,counts)).length := by
    rw [samples_ofFn,List.length_ofFn]
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    exact_mod_cast (show P.natDegree<n+1 by omega)
  apply coefficient_correct n _ hn hx hd P hdeg
  intro s hs
  rw [samples_ofFn] at hs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  rw [sample_value,hcounts i]
  change P.eval (node i.val : Rat)=_
  rw [node_value]
  field_simp

 theorem recover_ofFn (n : Nat) (counts : Fin (n+1)→Nat) (P : Polynomial Rat)
    (hdegree : P.natDegree≤n)
    (hcounts : ∀i,(counts i : Rat)=
      (63 : Rat)^(4*(i.val+1)*n)*P.eval (CountingMixerPolynomial.node i.val)) :
    value (recover (n,List.ofFn counts))=P.coeff n := by
  apply recover_correct n _ P hdegree
  intro i
  rw [List.getD_ofFn_of_lt counts i.isLt 0]
  exact hcounts i

 theorem recover_mixer_top {A I : Type} [Fintype A] [Fintype I]
    (w : A→Rat) (p q : A→I→Rat) (counts : List Nat)
    (hcounts : ∀i : Fin (Fintype.card I+1),(counts.getD i.val 0 : Rat)=
      (63 : Rat)^(4*(i.val+1)*Fintype.card I)*
        (CountingMixerPolynomial.polynomial w p q).eval (CountingMixerPolynomial.node i.val)) :
    value (recover (Fintype.card I,counts))=∑a,w a*∏i,p a i := by
  rw [recover_correct _ _ _ (CountingMixerPolynomial.degree_bound w p q) hcounts,
    CountingMixerPolynomial.top_coefficient]

 theorem divide_value (a b : Fraction) : value (divide a b)=value a/value b := by
  simp [divide,value,div_div_eq_mul_div]
  ring

 theorem divideNat_correct (a b : Fraction) (ha : a.2≠0) (hb : b.2≠0)
    (hpos : 0<value b) (n : Nat) (hn : value a=value b*(n : Rat)) : divideNat a b=n := by
  have hbnum : b.1≠0 := by intro hz; simp [value,hz] at hpos
  have hd : (divide a b).2≠0 := mul_ne_zero ha hbnum
  have hv : value (divide a b)=(n : Rat) := by rw [divide_value,hn]; field_simp
  have hdq : ((divide a b).2 : Rat)≠0 := by exact_mod_cast hd
  have hnum : (divide a b).1=(n : Int)*(divide a b).2 := by exact_mod_cast (div_eq_iff hdq).mp hv
  unfold divideNat
  rw [hnum,Int.mul_ediv_cancel _ hd]
  simp

 theorem recoverNat_correct (n : Nat) (counts : List Nat) (P : Polynomial Rat)
    (hdegree : P.natDegree≤n)
    (hcounts : ∀i : Fin (n+1),(counts.getD i.val 0 : Rat)=
      (63 : Rat)^(4*(i.val+1)*n)*P.eval (CountingMixerPolynomial.node i.val))
    (factor : Fraction) (hfactor : factor.2≠0) (hpos : 0<value factor)
    (answer : Nat) (hanswer : P.coeff n=value factor*(answer : Rat)) :
    recoverNat ((n,counts),factor)=answer := by
  apply divideNat_correct _ factor (recover_valid _) hfactor hpos answer
  rw [recover_correct n counts P hdegree hcounts]
  exact hanswer

#print axioms recover_correct
#print axioms recover_mixer_top
#print axioms recoverNat_correct
end SourceCountingReduction.ActualMixerInterpolation
