import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Pi

/-! In a finite isotypic decomposition over the complex numbers, invariance
is equivalent to a matrix of scalars on the multiplicity indices for each
irreducible carrier. This statement is independent of the choice of group. -/
noncomputable section
namespace IsotypicMultiplicityBlocks
open Representation
open scoped BigOperators
variable {G J : Type*} [Monoid G] [Fintype J] [DecidableEq J]
variable {V M : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, FiniteDimensional ℂ (V j)] [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
abbrev Space (V M : J → Type*) := ∀ j, M j → V j

def act (ρ : ∀ j, Representation ℂ G (V j)) (g : G) (x : Space V M) : Space V M :=
  fun j a => ρ j g (x j a)

private def put (j : J) (a : M j) : V j →ₗ[ℂ] Space V M :=
  (LinearMap.single ℂ (fun k => M k → V k) j).comp (LinearMap.single ℂ (fun _ : M j => V j) a)

private theorem act_put (ρ : ∀ j, Representation ℂ G (V j)) (g : G) (j : J)
    (a : M j) (v : V j) : act ρ g (put j a v) = put j a (ρ j g v) := by
  funext k b
  by_cases hj : k=j
  · subst k
    by_cases ha : b=a <;> simp [act,put,Pi.single_apply,ha]
  · simp [act,put,Pi.single_eq_of_ne hj]

private def block (A : Space V M →ₗ[ℂ] Space V M) (i j : J) (a : M i) (b : M j) :
    V j →ₗ[ℂ] V i := (LinearMap.proj a).comp ((LinearMap.proj i).comp (A.comp (put j b)))

private theorem sum_put (x : Space V M) : (∑ j, ∑ b : M j, put j b (x j b)) = x := by
  have h (j : J) : (∑ b : M j, put j b (x j b)) = Pi.single j (x j) := by
    simp only [put,LinearMap.comp_apply]
    rw [←map_sum]
    simp [Finset.univ_sum_single]
  simp_rw [h]
  exact Finset.univ_sum_single x

/-- The multiplicity matrix is completely unrestricted by commutation with
the given diagonal action. Distinct carriers are inequivalent irreducibles. -/
theorem commutant_iff (ρ : ∀ j, Representation ℂ G (V j)) [∀ j, IsIrreducible (ρ j)]
    (dis : ∀ i j, i≠j → IsEmpty ((ρ i).Equiv (ρ j)))
    (A : Space V M →ₗ[ℂ] Space V M) :
    (∀ g x, A (act ρ g x) = act ρ g (A x)) ↔
    ∃ B : ∀ j, Matrix (M j) (M j) ℂ, ∀ x i a, A x i a = ∑ b, B i a b • x i b := by
  constructor
  · intro ha
    let f (i j : J) (a : M i) (b : M j) : IntertwiningMap (ρ j) (ρ i) :=
      (block A i j a b).intertwiningMap_of_isIntertwiningMap _ _ (by
        intro g x
        change A (put j b (ρ j g x)) i a = ρ i g (A (put j b x) i a)
        rw [←act_put,ha]; rfl)
    have hs (i : J) (a b : M i) : ∃ c : ℂ, algebraMap ℂ _ c = f i i a b :=
      (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ i)).surjective _
    choose B hB using hs
    refine ⟨B,?_⟩
    intro x i a
    have h (j : J) (b : M j) (v : V j) (hne : j≠i) : f i j a b v = 0 := by
      letI := dis j i hne
      have he : f i j a b = 0 := Subsingleton.elim _ _
      rw [he]; rfl
    calc
      A x i a = ∑ j, ∑ b : M j, f i j a b (x j b) := by
        conv_lhs => rw [←sum_put x]
        simp only [map_sum,Finset.sum_apply]
        rfl
      _ = ∑ b, B i a b • x i b := by
        rw [Finset.sum_eq_single i]
        · apply Finset.sum_congr rfl
          intro b _
          rw [←hB]
          rfl
        · intro j _ hj
          exact Finset.sum_eq_zero (fun b _ => h j b _ hj)
        · simp
  · rintro ⟨B,hB⟩ g x
    funext i a
    rw [hB]; unfold act
    rw [hB,map_sum]
    simp only [map_smul]

#print axioms commutant_iff
end IsotypicMultiplicityBlocks
