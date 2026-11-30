import GluonHardness.BinaryMatrixUnitSamples

namespace BinaryMatrixUnitCorrect
open Finset BinaryGaussianArithmetic BinaryMatrixUnitEvaluator BinaryMatrixUnitSamples MatrixUnitMHVEvaluator
variable {n q : ℕ} (a b : Labels n q) (c : Fin n → G) (z : Fin n → ℂ)
variable (hz : ∀ i,Represents (c i) (z i))
local notation "s" => pack a b c

theorem point_rep (t : ℕ) : Represents (pnt t) (point t) := by simpa [pnt,point] using Represents.int ((t+1:ℕ):ℤ)

private theorem filter_count {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length=(l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

theorem balanced_iff : balanced s q=true ↔ BalancedMatrixUnitKernel.balanced a b := by
  simp only [balanced,List.all_eq_true,List.mem_range,decide_eq_true_eq,filter_count,pack,List.map_ofFn,
    List.sum_ofFn,BalancedMatrixUnitKernel.balanced,MatrixUnitCycleKernel.count]
  constructor
  · intro h i
    simpa [Function.comp_def,Fin.ext_iff] using h i i.isLt
  · intro h i hi
    simpa [Function.comp_def,Fin.ext_iff] using h ⟨i,hi⟩

include hz

theorem eligible_iff (t : ℕ) : eligible s t=true ↔ ∀ i j,z i-z j≠point t := by
  simp only [eligible,pack_length,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  have he (i j : Fin n) : (gap s (pnt t) i j).1=(0,0) ↔ z i-z j=point t := by
    have h := gap_rep a b c z hz (point_rep t) i j
    rw [←val_zero h.1,h.2,sub_eq_zero]
  constructor
  · intro h i j; exact fun eq => h i i.isLt j j.isLt ((he i j).mpr eq)
  · intro h i hi j hj eq; exact h ⟨i,hi⟩ ⟨j,hj⟩ ((he ⟨i,hi⟩ ⟨j,hj⟩).mp eq)

theorem nodes_eq : (BinaryMatrixUnitEvaluator.nodes s).toFinset=CycleRegulatorPolynomial.nodes z := by
  ext t
  simp [BinaryMatrixUnitEvaluator.nodes,CycleRegulatorPolynomial.nodes,CycleRegulatorPolynomial.candidateCount,
    CycleRegulatorPolynomial.degreeBound,pow_two,eligible_iff a b c z hz,point]

theorem qval_rep {d : G} {δ : ℂ} (hd : Represents d δ) :
    Represents (qval s d) (Qval z δ) := by
  have he : (univ : Finset (Fin n)).offDiag =
      (univ ×ˢ univ).filter (fun e : Fin n×Fin n => e.1≠e.2) := by ext e; simp
  rw [Qval,he,prod_filter,prod_product]
  unfold qval
  rw [pack_length]
  apply Represents.range_prod
  intro i
  apply Represents.range_prod
  intro j
  simp only [Fin.val_inj,ite_not]
  split_ifs
  · exact Represents.one
  · exact gap_rep a b c z hz hd i j

omit hz in
theorem weight_rep (ts : List ℕ) (ht : ts.Nodup) (t : ℕ) :
    Represents (weight ts t) (interpolationWeight ts.toFinset t) := by
  have he : ts.toFinset.erase t=ts.toFinset.filter (fun j => j≠t) := by ext j; simp [and_comm]
  rw [interpolationWeight,he,prod_filter,List.prod_toFinset _ ht]
  apply Represents.product
  intro j _
  simp only [ite_not]
  split_ifs
  · exact Represents.one
  · exact ((point_rep t).sub (point_rep j)).inv.mul (neg_rep (point_rep j))

theorem represents_value (r : Fin n) :
    Represents (BinaryMatrixUnitEvaluator.run s q r) (MatrixUnitMHVEvaluator.evaluate r a b z) := by
  classical
  unfold BinaryMatrixUnitEvaluator.run MatrixUnitMHVEvaluator.evaluate
  by_cases hb : BalancedMatrixUnitKernel.balanced a b
  · have hbool := (balanced_iff a b c).mpr hb
    unfold BalancedMatrixUnitKernel.balanced at hb
    simp only [ite_eq_left hbool,ite_eq_left hb,div_eq_mul_inv]
    apply Represents.mul
    · let ts := BinaryMatrixUnitEvaluator.nodes s
      have hn : ts.Nodup := List.nodup_range.filter _
      have he := nodes_eq a b c z hz
      rw [← he,List.sum_toFinset _ hn]
      apply Represents.sum
      intro t _
      exact ((qval_rep a b c z hz (point_rep t)).mul
        (sample_rep a b c z hz (point_rep t) r)).mul (weight_rep ts hn t)
    · exact (qval_rep a b c z hz Represents.zero).inv
  · have hbool : balanced s q ≠ true := fun h => hb ((balanced_iff a b c).mp h)
    unfold BalancedMatrixUnitKernel.balanced at hb
    simp only [ite_eq_right hbool,ite_eq_right hb]
    exact Represents.zero

theorem exact [Nontrivial (Fin n)] (r : Fin n) (h : Function.Injective z) :
    Represents (BinaryMatrixUnitEvaluator.run s q r) (MatrixUnitTraceCycle.traceSum a b z r) := by
  classical
  simpa only [MatrixUnitMHVEvaluator.exact r a b z h] using represents_value a b c z hz r

end BinaryMatrixUnitCorrect
