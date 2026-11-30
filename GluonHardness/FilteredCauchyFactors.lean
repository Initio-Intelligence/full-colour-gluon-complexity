import GluonHardness.CauchyMatrixInverse

noncomputable section
namespace FilteredCauchyFactors
open Finset Lagrange
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Field K]

def product (a : ι → κ) (c : κ) (f : ι → K) := ∏ j ∈ univ.filter (fun j => a j=c), f j
def node (a : ι → κ) (c : κ) (f : ι → K) (j : ι) :=
  product a c (fun k => if k=j then 1 else (f j-f k)⁻¹)

theorem as_product (a : ι → κ) (c : κ) (f : ι → K) :
    product a c f=∏ j : {i // a i=c},f j :=
  Finset.prod_subtype _ (by simp) _

theorem as_node {B : Type*} [Fintype B] [DecidableEq B] (a : ι → κ) (c : κ)
    (f : ι → K) (e : B ≃ {i // a i=c}) (j : B) :
    node a c f (e j)=nodalWeight univ (fun k => f (e k)) j := by
  rw [node,as_product,←Equiv.prod_comp e]
  rw [←Finset.mul_prod_erase _ _ (mem_univ j)]
  simp only [ite_true,mul_one,one_mul]
  apply prod_congr rfl
  intro k hk
  have hn : ((e k : {i // a i=c}):ι) ≠ e j := (Subtype.val_injective.comp e.injective).ne (mem_erase.mp hk).1
  simp [hn]

def left (a b : ι → κ) (x y : ι → K) (j : ι) :=
  -(product b (a j) (fun i => y j-x i))*node a (a j) y j
def right (a b : ι → κ) (x y : ι → K) (i : ι) :=
  product a (b i) (fun j => x i-y j)*node b (b i) x i

theorem left_eq (a b : ι → κ) (x y : ι → K) (c : κ)
    (m : {i // b i=c} ≃ {i // a i=c}) (j : {i // b i=c}) :
    left a b x y (m j)=CauchyMatrixInverse.leftFactor (fun i : {i // b i=c} => x i)
      (fun k => y (m k)) j := by
  rw [left,(m j).property,as_product,as_node a c y m j]
  rfl

theorem right_eq (a b : ι → κ) (x y : ι → K) (c : κ)
    (m : {i // b i=c} ≃ {i // a i=c}) (i : {i // b i=c}) :
    right a b x y i=CauchyMatrixInverse.rightFactor (fun j : {i // b i=c} => x j)
      (fun k => y (m k)) i := by
  rw [right,i.property,as_product,←Equiv.prod_comp m]
  have h := as_node b c x (Equiv.refl _) i
  simp only [Equiv.refl_apply] at h
  rw [h]
  rfl

end FilteredCauchyFactors
