import GluonHardness.FormalLogDet
import Mathlib.Data.List.NodupEquivFin

/-! Distinct commuting sources on the rows of a matrix of color blocks.
Coefficient extraction records the visit multiplicity of every external leg. -/
noncomputable section
open scoped BigOperators
namespace SourceCycleCoefficient
variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R]
abbrev Block (κ R : Type*) := Matrix κ κ R

def degree : List ι → (ι →₀ ℕ)
  | [] => 0
  | i::l => Finsupp.single i 1 + degree l

theorem degree_apply (l : List ι) (i : ι) : degree l i=l.count i := by
  induction l with
  | nil => simp [degree]
  | cons j l ih =>
    by_cases he : j=i <;> simp [degree,ih,Finsupp.single_apply,List.count_cons,he,eq_comm,Nat.add_comm]

def squarefree : ι →₀ ℕ := ∑ i : ι, Finsupp.single i 1

theorem squarefree_apply (i : ι) : squarefree i=1 := by
  simp [squarefree,Finset.sum_apply,Finsupp.single_apply]

theorem selects_all_once (l : List ι) : degree l=squarefree ↔ ∀ i, l.count i=1 := by
  constructor
  · intro h i; simpa [degree_apply,squarefree_apply] using DFunLike.congr_fun h i
  · intro h; ext i; rw [degree_apply,squarefree_apply,h]

def source (W : ι → ι → Block κ R) : Matrix (ι×κ) (ι×κ) (MvPolynomial ι R) :=
  fun i j => MvPolynomial.monomial (Finsupp.single i.1 1) (W i.1 j.1 i.2 j.2)

def walk (W : ι → ι → Block κ R) (i j : ι) : List ι → Block κ R
  | [] => W i j
  | k::l => W i k * walk W k j l

private theorem sum_cons {V : Type*} [AddCommMonoid V] (n : ℕ)
    (f : (Fin (n+1) → ι) → V) :
    ∑ w,f w = ∑ k,∑ u, f (Fin.cons k u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp]
  simp [Fintype.sum_prod_type,Fin.consEquiv_apply]

theorem sum_triple {A : Type*} [AddCommMonoid A] (f : List ι → A) :
    ∑ w : Fin 3 → ι, f (List.ofFn w) = ∑ i,∑ j,∑ k, f [i,j,k] := by
  let e (n : ℕ) := Fin.consEquiv (fun _ : Fin (n+1) => ι)
  have hs (n : ℕ) (g : List ι → A) :
      ∑ w : Fin (n+1) → ι, g (List.ofFn w) =
        ∑ i : ι,∑ w : Fin n → ι, g (i::List.ofFn w) := by
    rw [← (e n).sum_comp]
    simp [e,Fintype.sum_prod_type,Fin.consEquiv_apply]
  rw [hs 2 f]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs 1 (fun l => f (i::l))]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs 0 (fun l => f (i::j::l))]
  simp

theorem power_entry (W : ι → ι → Block κ R) (n : ℕ) (i j : ι) (a b : κ) :
    (source W ^ (n+1)) (i,a) (j,b) = ∑ w : Fin n → ι,
      MvPolynomial.monomial (degree (i::List.ofFn w)) (walk W i j (List.ofFn w) a b) := by
  induction n generalizing i a with
  | zero => simp [degree,walk,source]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,Fintype.sum_prod_type,sum_cons]
    apply Finset.sum_congr rfl
    intro k _
    simp only [ih,Finset.mul_sum,source,MvPolynomial.monomial_mul_monomial]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,walk,Matrix.mul_apply,degree,map_sum]

theorem trace_power (W : ι → ι → Block κ R) (n : ℕ) :
    (source W ^ (n+1)).trace = ∑ i,∑ w : Fin n → ι,
      MvPolynomial.monomial (degree (i::List.ofFn w)) ((walk W i i (List.ofFn w)).trace) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,power_entry,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem logarithm_source [Algebra ℚ R] (W : ι → ι → Block κ R) (n : ℕ) (d : ι →₀ ℕ) :
    (PowerSeries.coeff (n+1) (PowerSeries.logOf (FormalLogDet.pencil (source W)).det)).coeff d =
      algebraMap ℚ R (-1/(n+1 : ℚ)) * ∑ i,∑ w : Fin n → ι,
        if degree (i::List.ofFn w)=d then (walk W i i (List.ofFn w)).trace else 0 := by
  rw [FormalLogDet.coefficient,trace_power]
  have h (r : ℚ) : algebraMap ℚ (MvPolynomial ι R) r = MvPolynomial.C (algebraMap ℚ R r) :=
    IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ι R) r
  simp only [h,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]

theorem logarithm_squarefree [Algebra ℚ R] (W : ι → ι → Block κ R) (n : ℕ) :
    (PowerSeries.coeff (n+1) (PowerSeries.logOf (FormalLogDet.pencil (source W)).det)).coeff squarefree =
      algebraMap ℚ R (-1/(n+1 : ℚ)) * ∑ i,∑ w : Fin n → ι,
        if ∀ j, (i::List.ofFn w).count j=1 then (walk W i i (List.ofFn w)).trace else 0 := by
  simpa only [selects_all_once] using logarithm_source W n squarefree


/-- Trace weight of a closed walk with its first position marked. -/
def closedWeight (W : ι → ι → Block κ R) : List ι → R
  | [] => 0
  | i::l => (walk W i i l).trace

private theorem walk_append (W : ι → ι → Block κ R) (i j k : ι) (l m : List ι) :
    walk W i j (l ++ k::m) = walk W i k l * walk W k j m := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,walk,ih,Matrix.mul_assoc]

theorem closed_rotate (W : ι → ι → Block κ R) (l : List ι) (k : ℕ) :
    closedWeight W (l.rotate k) = closedWeight W l := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons i l =>
      rw [List.rotate_cons_succ,ih]
      cases l with
      | nil => rfl
      | cons j l =>
        change (walk W j j (l ++ [i])).trace = (W i j * walk W j i l).trace
        rw [walk_append,walk,Matrix.trace_mul_comm]

def selected (W : ι → ι → Block κ R) (l : List ι) : R :=
  if ∀ j, l.count j=1 then closedWeight W l else 0

theorem selected_rotate (W : ι → ι → Block κ R) (l : List ι) (k : ℕ) :
    selected W (l.rotate k) = selected W l := by
  have hc (j : ι) : (l.rotate k).count j = l.count j := (List.rotate_perm l k).count_eq _
  simp only [selected,hc,closed_rotate]

private theorem ofFn_shift {n : ℕ} (w : Fin (n+1) → ι) (k : Fin (n+1)) :
    List.ofFn (fun i => w (i+k)) = (List.ofFn w).rotate k.val := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.length_ofFn] at hj
    rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_add]

private theorem hits_once {n : ℕ} (w : Fin n → ι) (root : ι) :
    (∑ k, if w k=root then (1:R) else 0) = ((List.ofFn w).count root : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.count_cons]
    rw [ih (fun k => w k.succ)]
    by_cases h : w 0=root <;> simp [h,add_comm]

/-- Anchoring at a chosen external leg counts each oriented cycle once. -/
def cyclicSum (W : ι → ι → Block κ R) (n : ℕ) (root : ι) : R :=
  ∑ w : Fin (n+1) → ι, if w 0=root then selected W (List.ofFn w) else 0

theorem rooted_sum (W : ι → ι → Block κ R) (n : ℕ) (root : ι) :
    ∑ w : Fin (n+1) → ι, selected W (List.ofFn w) = (n+1:R)*cyclicSum W n root := by
  classical
  let mark (k : Fin (n+1)) (w : Fin (n+1) → ι) : R :=
    if w k=root then selected W (List.ofFn w) else 0
  have oneMark (w : Fin (n+1) → ι) :
      (∑ k, mark k w) = selected W (List.ofFn w) := by
    by_cases h : ∀ j, (List.ofFn w).count j=1
    · have hh := hits_once (R := R) w root
      rw [h root] at hh
      calc
        _ = (∑ k, if w k=root then (1:R) else 0) * selected W (List.ofFn w) := by
          simp only [mark,Finset.sum_mul,ite_mul,one_mul,zero_mul]
        _ = _ := by simp [hh]
    · simp only [mark,selected,if_neg h,ite_self,Finset.sum_const_zero]
  have each (k : Fin (n+1)) : (∑ w, mark k w) = cyclicSum W n root := by
    let e : (Fin (n+1) → ι) ≃ (Fin (n+1) → ι) :=
      { toFun := fun w i => w (i+k)
        invFun := fun w i => w (i-k)
        left_inv := fun w => by funext i; simp
        right_inv := fun w => by funext i; simp }
    unfold cyclicSum
    conv_rhs => rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro w _
    change mark k w = if w (0+k)=root then selected W (List.ofFn (fun i => w (i+k))) else 0
    rw [ofFn_shift w k,selected_rotate,zero_add]
  calc
    _ = ∑ w : Fin (n+1) → ι, ∑ k, mark k w := by simp only [oneMark]
    _ = ∑ k, ∑ w, mark k w := Finset.sum_comm
    _ = _ := by simp [each,nsmul_eq_mul]

theorem source_identity [Algebra ℚ R] (W : ι → ι → Block κ R) (n : ℕ) (root : ι) :
    (PowerSeries.coeff (n+1) (PowerSeries.logOf (FormalLogDet.pencil (source W)).det)).coeff squarefree =
      -cyclicSum W n root := by
  rw [logarithm_squarefree]
  have hs := sum_cons (ι := ι) n (fun w => selected W (List.ofFn w))
  simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ] at hs
  have h : (∑ i,∑ w : Fin n → ι, selected W (i::List.ofFn w)) =
      (n+1:R)*cyclicSum W n root := by
    rw [← hs]
    simpa only [List.ofFn_succ] using rooted_sum W n root
  change algebraMap ℚ R _ * (∑ i,∑ w : Fin n → ι, selected W (i::List.ofFn w)) = _
  rw [h,← mul_assoc]
  have hh : algebraMap ℚ R (-1/(n+1:ℚ)) * (n+1:R) = -1 := by
    have hx : (-1/(n+1:ℚ))*(n+1) = -1 := by field_simp
    simpa using congrArg (algebraMap ℚ R) hx
  rw [hh,neg_one_mul]

#print axioms source_identity


theorem squarefree_length {l : List ι} (h : ∀ j, l.count j=1) :
    l.length=Fintype.card ι := by
  simpa using Fintype.card_congr (List.getEquivOfForallCountEqOne l h)

theorem other_lengths [Algebra ℚ R] (W : ι → ι → Block κ R) (n : ℕ)
    (hn : n+1 ≠ Fintype.card ι) :
    (PowerSeries.coeff (n+1) (PowerSeries.logOf (FormalLogDet.pencil (source W)).det)).coeff squarefree=0 := by
  rw [logarithm_squarefree]
  have h (i : ι) (w : Fin n → ι) : ¬∀ j, (i::List.ofFn w).count j=1 :=
    fun hh => hn (by simpa using squarefree_length hh)
  simp only [h,ite_false,Finset.sum_const_zero,mul_zero]

section Cauchy
variable {K : Type*} [Field K]

def cauchy (T : ι → Block κ K) (z : ι → K) (i j : ι) : Block κ K :=
  (z i-z j)⁻¹ • T i

theorem cauchy_diagonal (T : ι → Block κ K) (z : ι → K) (i : ι) :
    cauchy T z i i=0 := by simp [cauchy]

def edgeProduct (z : ι → K) (i j : ι) : List ι → K
  | [] => z i-z j
  | k::l => (z i-z k)*edgeProduct z k j l

theorem cauchy_walk (T : ι → Block κ K) (z : ι → K) (i j : ι) (l : List ι) :
    walk (cauchy T z) i j l = (edgeProduct z i j l)⁻¹ • ((i::l).map T).prod := by
  induction l generalizing i with
  | nil => simp [walk,cauchy,edgeProduct]
  | cons k l ih =>
    simp [walk,ih,cauchy,edgeProduct,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]

/-- One marked start at the specified leg, and each label used once.
Reverse cyclic orders are separate summands. -/
def colorCycle (T : ι → Block κ K) (z : ι → K) (n : ℕ) (root : ι) : K :=
  ∑ w : Fin n → ι, if ∀ j, (root::List.ofFn w).count j=1 then
    (((root::List.ofFn w).map T).prod).trace / edgeProduct z root root (List.ofFn w) else 0

theorem cauchy_cycle (T : ι → Block κ K) (z : ι → K) (n : ℕ) (root : ι) :
    cyclicSum (cauchy T z) n root = colorCycle T z n root := by
  rw [cyclicSum,sum_cons]
  simp only [Fin.cons_zero,List.ofFn_succ,Fin.cons_succ]
  rw [Finset.sum_eq_single root]
  · simp only [ite_true,selected,closedWeight,cauchy_walk,Matrix.trace_smul,smul_eq_mul,
      colorCycle, div_eq_inv_mul]
  · intro b _ hb; simp [hb]
  · simp

/-- Squarefree coefficient of the literal scalar-entry determinant with
Cauchy color blocks, with the cyclic starting-position multiplicity removed. -/
theorem color_source_identity [Algebra ℚ K] (T : ι → Block κ K) (z : ι → K)
    (root : ι) {n : ℕ} (_hcard : Fintype.card ι=n+1) :
    (PowerSeries.coeff (n+1) (PowerSeries.logOf (FormalLogDet.pencil (source (cauchy T z))).det)).coeff squarefree =
      -colorCycle T z n root := by rw [source_identity _ n root,cauchy_cycle]
end Cauchy

#print axioms color_source_identity

end SourceCycleCoefficient
