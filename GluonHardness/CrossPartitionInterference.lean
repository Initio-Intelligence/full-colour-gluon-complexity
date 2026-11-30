import GluonHardness.FourGluonInterference
import Mathlib.Data.Fintype.BigOperators

/-! Four independent external bits, with two crossing pair partitions.
Each factor has the same squared norm and the same one-leg squared marginals
in both examples. The joint contraction distinguishes the examples. -/
namespace Color.CrossPartitionInterference
open Finset FourGluonInterference
abbrev Pair := Bool → Bool → ℤ
def diagonal : Pair := fun i j => if i=j then 1 else 0
def offDiagonal : Pair := fun i j => if i=j then 0 else 1
def norm (A : Pair) := ∑ i, ∑ j, (A i j)^2
def marginals (A : Pair) := (fun i => ∑ j,(A i j)^2, fun j => ∑ i,(A i j)^2)
def cross (A B C D : Pair) := ∑ i, ∑ j, ∑ k, ∑ l,A i j*B k l*C i k*D j l

theorem equal_data : norm diagonal=norm offDiagonal ∧ marginals diagonal=marginals offDiagonal := by
  constructor
  · decide
  · apply Prod.ext <;> funext i <;> cases i <;> decide

theorem different_cross : cross diagonal diagonal diagonal diagonal=2 ∧
    cross diagonal diagonal diagonal offDiagonal=0 := by decide

/-- Even retaining every factor's two labeled one-leg squared marginals
does not determine the crossed contraction. -/
theorem no_reconstruction : ¬ ∃ f : ((Bool → ℤ) × (Bool → ℤ)) →
    ((Bool → ℤ) × (Bool → ℤ)) → ((Bool → ℤ) × (Bool → ℤ)) → ((Bool → ℤ) × (Bool → ℤ)) → ℤ,
    ∀ A B C D : Pair, f (marginals A) (marginals B) (marginals C) (marginals D)=cross A B C D := by
  rintro ⟨f,h⟩
  have h₁ := h diagonal diagonal diagonal diagonal
  have h₂ := h diagonal diagonal diagonal offDiagonal
  rw [←equal_data.2,different_cross.2] at h₂
  rw [different_cross.1] at h₁
  omega

/-- The same loss occurs for the two SU(3) channel tensors when the
relative phase of their coefficients changes. -/
theorem no_channel_norm_rule : ¬ ∃ F : ℝ → ℝ → ℝ, ∀ A B : ℂ,
    F (72*Complex.normSq A) (72*Complex.normSq B)=
      ∑ c,Complex.normSq ((cs c:ℂ)*A+(ct c:ℂ)*B) := by
  rintro ⟨F,h⟩
  have h₁ := h 1 1
  have h₂ := h 1 (-1)
  rw [color_sum] at h₁ h₂
  norm_num at h₁ h₂
  linarith

end Color.CrossPartitionInterference
