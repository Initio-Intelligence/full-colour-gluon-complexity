import GluonHardness.SourceCycleCoefficient
import GluonHardness.SpinorEikonal

/-! Conversion between the spinor denominator and the Cauchy cycle on one patch. -/
noncomputable section
namespace CyclicSpinorPatch
open SourceCycleCoefficient
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

def spinor (t z : ι → K) (i : ι) : Fin 2 → K := ![t i,t i*z i]

theorem bracket_patch (t z : ι → K) (i j : ι) :
    SpinorEikonal.bracket (spinor t z i) (spinor t z j) =
      -(t i*t j)*(z i-z j) := by simp [SpinorEikonal.bracket,spinor]; ring

def edges (s : ι → Fin 2 → K) (i j : ι) : List ι → K
  | [] => SpinorEikonal.bracket (s i) (s j)
  | k::l => SpinorEikonal.bracket (s i) (s k) * edges s k j l

theorem patch_path (t z : ι → K) (i j : ι) (l : List ι) :
    edges (spinor t z) i j l = (-1:K)^(l.length+1) * (t i*t j) *
      ((l.map t).prod)^2 * edgeProduct z i j l := by
  induction l generalizing i with
  | nil => simp [edges,bracket_patch,edgeProduct]
  | cons a l ih =>
    simp only [edges,bracket_patch,ih,edgeProduct,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

theorem patch_cycle (t z : ι → K) (i : ι) (l : List ι) (h : ∀ j, (i::l).count j=1) :
    edges (spinor t z) i i l = (-1:K)^(Fintype.card ι) * (∏ j,t j)^2 *
      edgeProduct z i i l := by
  let v := i::l
  let e := List.getEquivOfForallCountEqOne v h
  have ht : (v.map t).prod = ∏ j,t j := by
    rw [← e.prod_comp t]
    simp only [e,List.getEquivOfForallCountEqOne_apply]
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map,List.length_ofFn]
    · intro j _ _; simp only [List.getElem_ofFn,List.getElem_map]
  change t i * (l.map t).prod = _ at ht
  rw [patch_path,←squarefree_length h,←ht]
  simp only [List.length_cons]
  ring

/-- The fixed-helicity Parke–Taylor trace sum on the patch, with the common
MHV numerator retained. -/
def mhvTraceSum (T : ι → Block κ K) (s : ι → Fin 2 → K) (root a b : ι) (n : ℕ) : K :=
  ∑ w : Fin n → ι, if ∀ j, (root::List.ofFn w).count j=1 then
    SpinorEikonal.bracket (s a) (s b)^4 * (((root::List.ofFn w).map T).prod).trace /
      edges s root root (List.ofFn w) else 0

theorem patch_conversion (T : ι → Block κ K) (t z : ι → K) (root a b : ι) (n : ℕ) :
    mhvTraceSum T (spinor t z) root a b n =
      (SpinorEikonal.bracket (spinor t z a) (spinor t z b))^4 /
        ((-1:K)^Fintype.card ι * (∏ j,t j)^2) * colorCycle T z n root := by
  unfold mhvTraceSum colorCycle
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  split
  next h => rw [patch_cycle t z root _ h]; ring_nf
  next _ => simp

#print axioms patch_conversion
end CyclicSpinorPatch
