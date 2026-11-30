import GluonHardness.ProjectedColorChain
import GluonHardness.RealNullSpinors

/-! Evaluation of the projected DDM sum of Parke–Taylor terms. The inputs
are the ordered formula and the literal color-chain matrices. -/
noncomputable section
namespace Color.ProjectedParkeTaylor
open SpinorEikonal ProjectedColorChain RealNullSpinors FourGluonSeed
open scoped Matrix

variable {ι : Type*}
abbrev angle (s : ι → Spinor) (a b : ι) := bracket (s a) (s b)

def orderedTerm (s : ι → Spinor) (a b : ι) (order : List ι) : ℂ :=
  Complex.I * (angle s a b)^4 / angle s b a * path s a b order

def projected (g : ℂ) (s : ι → Spinor) (a b : ι) (l : List ι) : ℂ :=
  (l.permutations'.map (fun order =>
    g^l.length * (positive ⬝ᵥ (generator 2 ^ order.length *ᵥ negative)) *
      orderedTerm s a b order)).sum

theorem projected_eq (g : ℂ) (s : ι → Spinor) (a b : ι) (l : List ι)
    (reg : ∀ i j, i≠j → angle s i j≠0) (ab : a≠b)
    (al : a∉l) (bl : b∉l) (hl : l.Nodup) :
    projected g s a b l =
      -Complex.I * (-rootTwo*g)^l.length * (angle s a b)^(l.length+2) /
        (l.map (fun j => angle s a j * angle s j b)).prod := by
  let w := g^l.length * (-rootTwo)^l.length * (Complex.I * angle s a b^4 / angle s b a)
  have same : projected g s a b l = w * (l.permutations'.map (path s a b)).sum := by
    unfold projected
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [chain, (List.mem_permutations'.mp ht).length_eq]
    unfold w orderedTerm
    ring
  have hba : angle s b a = -angle s a b := by unfold angle bracket; ring
  have h := reg a b ab
  rw [same, permutation_sum s reg a b l ab al bl hl]
  change w * (angle s a b ^ l.length / (angle s a b * _)) = _
  unfold w
  rw [hba,pow_add,mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg]
  field_simp [h]

private theorem norm_product (s : ι → Spinor) (a b : ι) (l : List ι) :
    Complex.normSq (l.map (fun j => angle s a j * angle s j b)).prod =
      (l.map (fun j => Complex.normSq (angle s a j) * Complex.normSq (angle s j b))).prod := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.map_cons, List.prod_cons, Complex.normSq_mul, ih]

theorem norm_eq_invariants (g : ℂ) (s : ι → Spinor) (p : ι → R4)
    (sign : ι → ℝ) (hs : ∀ j, sign j=1 ∨ sign j= -1)
    (hp : ∀ j, p j=sign j • momentumOf (s j)) (a b : ι) (l : List ι)
    (reg : ∀ i j, i≠j → angle s i j≠0) (ab : a≠b)
    (al : a∉l) (bl : b∉l) (hl : l.Nodup) :
    Complex.normSq (projected g s a b l) =
      2^l.length * Complex.normSq g^l.length * |2*dot (p a) (p b)|^(l.length+2) /
      (l.map (fun j => |2*dot (p a) (p j)| * |2*dot (p j) (p b)|)).prod := by
  have hb (i j : ι) : Complex.normSq (angle s i j) = |2*dot (p i) (p j)| :=
    signed_bracket_normSq (hs i) (hs j) (hp i) (hp j)
  have hr : Complex.normSq rootTwo = 2 := by
    simp [rootTwo, Complex.normSq_ofReal, ← sq, Real.sq_sqrt]
  rw [projected_eq g s a b l reg ab al bl hl, Complex.normSq_div, norm_product]
  simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, map_pow, hr,
    one_mul, mul_pow, hb]

#print axioms projected_eq
#print axioms norm_eq_invariants
end Color.ProjectedParkeTaylor
