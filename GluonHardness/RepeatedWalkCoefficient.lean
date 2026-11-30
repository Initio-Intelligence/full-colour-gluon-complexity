import GluonHardness.SourceCycleCoefficient
/-! A repeated external-label monomial in the multivariate logarithm. -/
noncomputable section
namespace RepeatedWalkCoefficient
open SourceCycleCoefficient Matrix
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K] [CharZero K]

private theorem allowed {i j a : ι} {l : List ι} (h : degree l=degree [i,j,i,j])
    (ha : a∈l) : a=i ∨ a=j := by
  by_contra! hn
  have hh := DFunLike.congr_fun h a
  simp only [degree_apply] at hh
  have hp := List.count_pos_iff.mpr ha
  simp [List.count_cons,hn.1.symm,hn.2.symm,hn.1,hn.2] at hh
  omega

private def pick (i j a b c d : ι) (u v : K) : K :=
    (if a=i ∧ b=j ∧ c=i ∧ d=j then u else 0) +
    (if a=j ∧ b=i ∧ c=j ∧ d=i then v else 0)

private theorem select (W : ι → ι → Block κ K) (hz : ∀ k, W k k=0)
    (i j : ι) (hij : i≠j) (a b c d : ι) :
    (if degree [a,b,c,d]=degree [i,j,i,j] then (walk W a a [b,c,d]).trace else 0) =
      pick i j a b c d (walk W i i [j,i,j]).trace (walk W j j [i,j,i]).trace := by
  have hr : degree [j,i,j,i]=degree [i,j,i,j] := by simp only [degree]; abel
  by_cases h : degree [a,b,c,d]=degree [i,j,i,j]
  · have ha := allowed h (by simp : a∈[a,b,c,d])
    have hb := allowed h (by simp : b∈[a,b,c,d])
    have hc := allowed h (by simp : c∈[a,b,c,d])
    have hd := allowed h (by simp : d∈[a,b,c,d])
    rw [if_pos h]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
      simp_all [walk,pick,hij,Ne.symm hij]
  · rw [if_neg h]
    have ha : ¬(a=i ∧ b=j ∧ c=i ∧ d=j) := by rintro ⟨rfl,rfl,rfl,rfl⟩; exact h rfl
    have hb : ¬(a=j ∧ b=i ∧ c=j ∧ d=i) := by rintro ⟨rfl,rfl,rfl,rfl⟩; exact h hr
    simp [pick,ha,hb]

private theorem sum_pick (i j : ι) (u v : K) :
    (∑ a : ι,∑ b : ι,∑ c : ι,∑ d : ι, pick i j a b c d u v) = u+v := by
  simp only [pick,Finset.sum_add_distrib,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem weight (W : ι → ι → Block κ K) (hz : ∀ k,W k k=0) (i j : ι) (hij : i≠j) :
    (PowerSeries.coeff 4 (PowerSeries.logOf (FormalLogDet.pencil (source W)).det)).coeff
      (degree [i,j,i,j]) = - (walk W i i [j,i,j]).trace / 2 := by
  rw [logarithm_source W 3]
  have expand_walks (a : ι) :
      (∑ w : Fin 3 → ι, if degree (a::List.ofFn w)=degree [i,j,i,j]
        then (walk W a a (List.ofFn w)).trace else 0) =
      ∑ b : ι,∑ c : ι,∑ d : ι, pick i j a b c d
        (walk W i i [j,i,j]).trace (walk W j j [i,j,i]).trace := by
    rw [sum_triple (fun l => if degree (a::l)=degree [i,j,i,j] then (walk W a a l).trace else 0)]
    simp only [select W hz i j hij]
  simp only [expand_walks,sum_pick]
  have rot := closed_rotate W [i,j,i,j] 1
  change (walk W j j [i,j,i]).trace = (walk W i i [j,i,j]).trace at rot
  rw [rot]
  norm_num; ring

theorem cauchy_repetition (T : ι → Block κ K) (z : ι → K) (i j : ι) (hij : i≠j) :
    (PowerSeries.coeff 4 (PowerSeries.logOf (FormalLogDet.pencil (source (cauchy T z))).det)).coeff
      (degree [i,j,i,j]) = -(T i*T j*T i*T j).trace / (2*(z i-z j)^4) := by
  rw [weight _ (cauchy_diagonal T z) i j hij,cauchy_walk]
  simp only [edgeProduct,Matrix.trace_smul,smul_eq_mul,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,Matrix.mul_assoc]
  have h : z j-z i = -(z i-z j) := by ring
  rw [h]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,← inv_pow,inv_neg]
  ring

#print axioms cauchy_repetition
end RepeatedWalkCoefficient
