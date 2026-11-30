import GluonHardness.CycleRegulatorPolynomial
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

/-! The trace of a cyclic word in matrix units and the regulated Hamiltonian sum. -/
noncomputable section
namespace MatrixUnitTraceCycle
open Finset Equiv Matrix MatrixUnitCycleKernel
open scoped Topology
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

def unit (a b : ι → κ) (i : ι) : Matrix κ κ K := Matrix.single (a i) (b i) 1
def delta (u v : κ) : K := if u=v then 1 else 0

private theorem path (a b : ι → κ) (p : Perm ι) (u : κ) (i : ι) (k : ℕ) :
    ((Matrix.single u (b i) (1:K)) * ((List.iterate p (p i) k).map (unit a b)).prod).trace =
      ((List.iterate p i k).map (fun j => (delta (b j) (a (p j)):K))).prod *
        delta (b ((p^k) i)) u := by
  induction k generalizing i with
  | zero =>
    by_cases h : u=b i
    · simp [h,delta]
    · simp [trace_single_eq_of_ne _ _ _ h,delta,Ne.symm h]
  | succ k ih =>
    simp only [List.iterate,List.map_cons,List.prod_cons,←Matrix.mul_assoc]
    by_cases h : b i=a (p i)
    · rw [show Matrix.single u (b i) (1:K)*unit a b (p i)=Matrix.single u (b (p i)) 1 by simp [unit,h]]
      rw [ih]
      simp [delta,h,pow_succ]
    · rw [show Matrix.single u (b i) (1:K)*unit a b (p i)=0 by
        exact Matrix.single_mul_single_of_ne _ _ _ _ h _]
      simp [delta,h]

theorem trace_cycle [Nontrivial ι] (a b : ι → κ) (p : Perm ι) (hp : p.IsCycleOn Set.univ) (r : ι) :
    (((p.toList r).map (unit (K:=K) a b)).prod).trace = ∏ i,delta (b i) (a (p i)) := by
  let n := (p.cycleOf r).support.card
  have hn : 0<n := by
    simpa only [Perm.length_toList,n] using (p.length_toList_pos_of_mem_support r
      (Perm.mem_support.mpr (hp.apply_ne Set.nontrivial_univ (Set.mem_univ r))))
  have hreturn : (p^n) r=r := by
    have h := Perm.pow_mod_card_support_cycleOf_self_apply p n r
    simpa [n] using h.symm
  have hall : (p.toList r).toFinset=univ := by
    ext i
    simp only [List.mem_toFinset,mem_univ,true_iff,iff_true]
    exact Perm.mem_toList_iff.mpr ⟨hp.2 (Set.mem_univ r) (Set.mem_univ i),
      Perm.mem_support.mpr (hp.apply_ne Set.nontrivial_univ (Set.mem_univ r))⟩
  rw [←hall,List.prod_toFinset _ (Perm.nodup_toList p r)]
  change (((List.iterate p r n).map (unit a b)).prod).trace=_
  change _=((List.iterate p r n).map (fun i => (delta (b i) (a (p i)):K))).prod
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk] at hreturn ⊢
  rw [List.iterate_add p r k 1]
  conv_lhs => rw [←List.iterate_add,List.iterate]
  simp only [List.map_cons,List.prod_cons,unit]
  rw [path a b p (a r) r k]
  simp [Perm.iterate_eq_pow,pow_succ',Perm.mul_apply] at hreturn ⊢
  simp [hreturn]

def traceSum (a b : ι → κ) (z : ι → K) (r : ι) : K := by
  classical
  exact ∑ p : Perm ι, if p.IsCycleOn Set.univ then
    (((p.toList r).map (unit (K:=K) a b)).prod).trace / (∏ i,(z i-z (p i))) else 0

theorem trace_eq_kernel [Nontrivial ι] (a b : ι → κ) (z : ι → K) (r : ι) :
    traceSum a b z r=hamiltonian (regulated a b z 0) := by
  classical
  apply sum_congr rfl
  intro p _
  by_cases hp : p.IsCycleOn Set.univ
  · simp only [hp,ite_true,trace_cycle a b p hp r,regulated,masked,sub_zero,div_eq_mul_inv,
      ← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : b i=a (p i) <;> simp [delta,h]
  · simp [hp]

theorem limit_trace [Nontrivial ι] (a b : ι → κ) (z : ι → ℂ) (hz : Function.Injective z) (r : ι) :
    Filter.Tendsto (fun d => hamiltonian (regulated a b z d)) (𝓝 0) (𝓝 (traceSum a b z r)) := by
  classical
  rw [trace_eq_kernel]
  unfold hamiltonian
  apply tendsto_finsetSum
  intro p _
  by_cases hp : p.IsCycleOn Set.univ
  · simp only [hp,ite_true,regulated,masked]
    apply tendsto_finsetProd
    intro i _
    by_cases hm : b i=a (p i)
    · simp only [hm,ite_true]
      exact (Filter.Tendsto.sub tendsto_const_nhds Filter.tendsto_id).inv₀ (by
        simpa using sub_ne_zero.mpr (hz.ne (hp.apply_ne Set.nontrivial_univ (Set.mem_univ i)).symm))
    · simpa [hm] using (tendsto_const_nhds (x := (0:ℂ)) : Filter.Tendsto _ (𝓝 (0:ℂ)) _)
  · simpa [hp] using (tendsto_const_nhds (x := (0:ℂ)) : Filter.Tendsto _ (𝓝 (0:ℂ)) _)

end MatrixUnitTraceCycle
