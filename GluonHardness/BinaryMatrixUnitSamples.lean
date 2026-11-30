import GluonHardness.BinaryMatrixUnitEvaluator
import GluonHardness.GaussianRationalRepresentation
import GluonHardness.MatrixUnitMHVEvaluator

namespace BinaryMatrixUnitSamples
open Finset BinaryGaussianArithmetic BinaryMatrixUnitEvaluator MatrixUnitMHVEvaluator
variable {n q : ℕ}
def pack (a b : Labels n q) (c : Fin n → G) : Input := List.ofFn (fun i => (((a i).val,(b i).val),c i))

@[simp] theorem pack_length (a b : Labels n q) (c : Fin n → G) : (pack a b c).length=n := by simp [pack]
@[simp] theorem leg_pack (a b : Labels n q) (c : Fin n → G) (i : Fin n) :
    leg (pack a b c) i=(((a i).val,(b i).val),c i) := by simp [leg,pack,List.getD_eq_getElem?_getD]

variable (a b : Labels n q) (c : Fin n → G) (z : Fin n → ℂ)
variable (hz : ∀ i,Represents (c i) (z i)) {d : G} {δ : ℂ}
local notation "s" => pack a b c

theorem neg_rep {u : G} {x : ℂ} (h : Represents u x) : Represents (neg u) (-x) := by
  simpa [neg] using Represents.zero.sub h

include hz

theorem diff_rep (i j : Fin n) : Represents (diff s i j) (z i-z j) := by
  simpa [diff] using (hz i).sub (hz j)

theorem gap_rep (hd : Represents d δ) (i j : Fin n) : Represents (gap s d i j) (z i-z j-δ) :=
  (diff_rep a b c z hz i j).sub hd

theorem kernel_rep (hd : Represents d δ) (i j : Fin n) :
    Represents (kernel s d i j) (MatrixUnitCycleKernel.regulated a b z δ i j) := by
  simp only [kernel,leg_pack,Fin.val_inj,MatrixUnitCycleKernel.regulated,MatrixUnitCycleKernel.masked]
  split_ifs
  · exact (gap_rep a b c z hz hd i j).inv
  · exact Represents.zero

omit hz in
private theorem nodes_rep (labels : Labels n q) (u : Fin n → ℂ) (j : Fin n) (f : ℕ → G)
    (h : ∀ k : Fin n, Represents (f k) (if labels k=labels j ∧ k≠j then (u j-u k)⁻¹ else 1)) :
    Represents (pr n f) (FilteredCauchyFactors.node labels (labels j) u j) := by
  unfold FilteredCauchyFactors.node FilteredCauchyFactors.product
  rw [prod_filter]
  apply Represents.range_prod
  intro k
  simpa only [ite_and,ite_not] using h k

theorem left_rep (hd : Represents d δ) (j : Fin n) :
    Represents (BinaryMatrixUnitEvaluator.left s d j) (FilteredCauchyFactors.left a b z (fun i => z i+δ) j) := by
  unfold BinaryMatrixUnitEvaluator.left FilteredCauchyFactors.left
  rw [pack_length]
  apply Represents.mul
  · apply neg_rep
    unfold FilteredCauchyFactors.product
    rw [prod_filter]
    apply Represents.range_prod
    intro i
    simp only [leg_pack,ne_eq,Fin.val_inj]
    split_ifs
    · convert neg_rep (gap_rep a b c z hz hd i j) using 1 <;> ring
    · exact Represents.one
  · apply nodes_rep
    intro k
    simp only [leg_pack,ne_eq,Fin.val_inj]
    split_ifs
    · simpa using (diff_rep a b c z hz j k).inv
    · exact Represents.one

theorem right_rep (hd : Represents d δ) (i : Fin n) :
    Represents (BinaryMatrixUnitEvaluator.right s d i) (FilteredCauchyFactors.right a b z (fun j => z j+δ) i) := by
  unfold BinaryMatrixUnitEvaluator.right FilteredCauchyFactors.right
  rw [pack_length]
  apply Represents.mul
  · unfold FilteredCauchyFactors.product
    rw [prod_filter]
    apply Represents.range_prod
    intro j
    simp only [leg_pack,ne_eq,Fin.val_inj]
    split_ifs
    · convert gap_rep a b c z hz hd i j using 1 <;> ring
    · exact Represents.one
  · apply nodes_rep
    intro k
    simp only [leg_pack,ne_eq,Fin.val_inj]
    split_ifs
    · exact (diff_rep a b c z hz i k).inv
    · exact Represents.one

theorem sample_rep (hd : Represents d δ) (r : Fin n) :
    Represents (BinaryMatrixUnitEvaluator.sample s d r) (MatrixUnitMHVEvaluator.sample r a b z δ) := by
  classical
  unfold BinaryMatrixUnitEvaluator.sample MatrixUnitMHVEvaluator.sample
  simp only [pack_length,DensePivotDeterminant.correct,DensePivotDeterminant.unpack_pack]
  apply Represents.mul
  · apply Represents.mul
    · have hs : (-1:ℂ)^n=if n%2=0 then 1 else -1 := by
        rw [←Nat.mod_add_div n 2,pow_add,pow_mul]
        have h := Nat.mod_lt n (by decide : 0<2)
        rcases (show n%2=0 ∨ n%2=1 by omega) with he | he <;> simp [he]
      rw [hs]; split_ifs
      · exact Represents.one
      · simpa using Represents.int (-1)
    · apply Represents.matrix
      exact kernel_rep a b c z hz hd
  · apply Represents.matrix
    intro i j
    simp only [correction,ne_eq,Fin.val_inj,Matrix.of_apply,pow_two]
    apply Represents.sub
    · split_ifs
      · exact Represents.one
      · exact Represents.zero
    · simpa using ((left_rep a b c z hz hd i).mul (right_rep a b c z hz hd i)).mul
        ((kernel_rep a b c z hz hd i j).mul (kernel_rep a b c z hz hd i j))

end BinaryMatrixUnitSamples
