import GluonHardness.GaussianRationalDeterminant

namespace BinaryGaussianArithmetic
open Finset
/-- The binary triple has a legal denominator and decodes to the given value. -/
def Represents (u : G) (x : ℂ) : Prop := Valid u ∧ val u=x

namespace Represents
variable {u v : G} {x y : ℂ}

theorem int (i : ℤ) : Represents (integer i) (i:ℂ) := ⟨valid_integer i,val_integer i⟩
theorem zero : Represents (integer 0) 0 := by simpa using int 0
theorem one : Represents (integer 1) 1 := by simpa using int 1
theorem sub (h : Represents u x) (k : Represents v y) : Represents (minus u v) (x-y) :=
  ⟨valid_minus h.1 k.1,by rw [val_minus h.1 k.1,h.2,k.2]⟩
theorem mul (h : Represents u x) (k : Represents v y) : Represents (times u v) (x*y) :=
  ⟨valid_times h.1 k.1,by rw [val_times,h.2,k.2]⟩
theorem inv (h : Represents u x) : Represents (inverse u) x⁻¹ :=
  ⟨valid_inverse _,by rw [val_inverse,h.2]⟩

theorem product {α : Type*} (l : List α) (f : α → G) (g : α → ℂ)
    (h : ∀ i∈l,Represents (f i) (g i)) : Represents (listProd (l.map f)) (l.map g).prod := by
  refine ⟨valid_product _ ?_,?_⟩
  · intro z hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz; exact (h i hi).1
  · rw [val_product,List.map_map]
    exact congrArg List.prod (List.map_congr_left (fun i hi => (h i hi).2))

theorem sum {α : Type*} (l : List α) (f : α → G) (g : α → ℂ)
    (h : ∀ i∈l,Represents (f i) (g i)) : Represents (listSum (l.map f)) (l.map g).sum := by
  have hv : ∀ z∈l.map f,Valid z := by
    intro z hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz; exact (h i hi).1
  refine ⟨valid_sum _ hv,?_⟩
  rw [val_sum _ hv,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i hi => (h i hi).2))

theorem range_prod {n : ℕ} (f : ℕ → G) (g : Fin n → ℂ)
    (h : ∀ i : Fin n,Represents (f i) (g i)) :
    Represents (listProd ((List.range n).map f)) (∏ i,g i) := by
  rw [Color.EncodedCurrentDenominatorSemantics.range_map_ofFn]
  have hp := product (List.finRange n) (fun i => f i.val) g (fun i _ => h i)
  simpa [List.finRange,List.map_ofFn,List.prod_ofFn,Function.comp_def] using hp

theorem matrix {n : ℕ} (f : ℕ → ℕ → G) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j : Fin n,Represents (f i j) (A i j)) :
    Represents (GaussianRationalDeterminant.run ((List.range n).map (fun i => (List.range n).map (f i)))) A.det := by
  let B : Matrix (Fin n) (Fin n) G := fun i j => f i j
  have he : (List.range n).map (fun i => (List.range n).map (f i)) = GaussianRationalDeterminant.rows B := by
    simp [GaussianRationalDeterminant.rows,B, Color.EncodedCurrentDenominatorSemantics.range_map_ofFn]
  rw [he]
  refine ⟨GaussianRationalDeterminant.valid _,?_⟩
  rw [GaussianRationalDeterminant.correct _ (fun i j => (h i j).1)]
  exact congrArg Matrix.det (Matrix.ext (fun i j => (h i j).2))

end Represents
end BinaryGaussianArithmetic
