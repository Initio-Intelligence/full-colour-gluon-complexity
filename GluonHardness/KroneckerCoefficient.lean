import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.List.Indexes
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! Bounded multivariate exponents have an injective base-B encoding. -/
noncomputable section
namespace KroneckerCoefficient
open scoped BigOperators
open Polynomial

def exponent {n : Nat} (B : Nat) (d : Fin n →₀ Nat) : Nat :=
  ∑ i : Fin n,B^i.val*d i

theorem exponent_injective {n : Nat} (B : Nat) (hB : 1<B)
    (d f : Fin n →₀ Nat) (hd : ∀ i,d i<B) (hf : ∀ i,f i<B)
    (h : exponent B d=exponent B f) : d=f := by
  apply Finsupp.ext
  apply congrFun
  apply List.ofFn_inj.mp
  apply Nat.ofDigits_inj_of_len_eq hB (by simp)
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hd i
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hf i
  · simpa only [Nat.ofDigits_eq_sum_mapIdx,List.mapIdx_eq_ofFn,List.get_ofFn,
      List.length_ofFn,Fin.val_cast,Fin.cast_cast,Fin.cast_eq_self,exponent,mul_comm,List.sum_ofFn] using h

def encode {n : Nat} (B : Nat) (p : MvPolynomial (Fin n) Rat) : Rat[X] :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.X^(B^i.val)) p

theorem encode_monomial {n : Nat} (B : Nat) (d : Fin n →₀ Nat) (a : Rat) :
    encode B (MvPolynomial.monomial d a)=Polynomial.C a*Polynomial.X^(exponent B d) := by
  rw [encode,MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_pow]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

#print axioms exponent_injective
#print axioms encode_monomial

theorem encode_eq_sum {n : Nat} (B : Nat) (p : MvPolynomial (Fin n) Rat) :
    encode B p=∑ d ∈ p.support,Polynomial.C (p.coeff d)*Polynomial.X^(exponent B d) := by
  conv_lhs => rw [p.as_sum]
  rw [encode,MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact encode_monomial B d (p.coeff d)

/-- No coefficient aliasing occurs when every exponent is below the base. -/
theorem coefficient_correct {n : Nat} (B : Nat) (hB : 1<B)
    (p : MvPolynomial (Fin n) Rat) (hp : ∀ f ∈ p.support,∀ i,f i<B)
    (d : Fin n →₀ Nat) (hd : ∀ i,d i<B) :
    (encode B p).coeff (exponent B d)=p.coeff d := by
  rw [encode_eq_sum,Polynomial.finsetSum_coeff]
  classical
  rw [Finset.sum_eq_single d]
  · simp
  · intro f hf hfd
    have hne : exponent B f≠exponent B d := fun he =>
      hfd (exponent_injective B hB f d (hp f hf) hd he)
    simp [Ne.symm hne]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

#print axioms coefficient_correct

def digits {n B : Nat} (d : Fin n → Fin B) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (fun i => (d i).val)

@[simp] theorem digits_apply {n B : Nat} (d : Fin n → Fin B) (i : Fin n) :
    digits d i=(d i).val := rfl

theorem digits_injective {n B : Nat} : Function.Injective (@digits n B) := by
  intro d f h
  funext i
  apply Fin.ext
  exact congrArg (fun a : Fin n →₀ Nat => a i) h

/-- Explicit finite box reconstruction: the summation uses B^n entries, not
the potentially exponentially large coloring expansion defining p. -/
theorem decoded_eval {n : Nat} (B : Nat) (hB : 1<B)
    (p : MvPolynomial (Fin n) Rat) (hp : ∀ f ∈ p.support,∀ i,f i<B)
    (z : Fin n → Rat) :
    MvPolynomial.eval z p=
      ∑ d : Fin n → Fin B,(encode B p).coeff (exponent B (digits d))*
        ∏ i : Fin n,z i^(d i).val := by
  classical
  let box : Finset (Fin n →₀ Nat) := Finset.univ.image (@digits n B)
  have hs : p.support⊆box := by
    intro d hd
    apply Finset.mem_image.mpr
    refine ⟨(fun i => ⟨d i,hp d hd i⟩),Finset.mem_univ _,?_⟩
    ext i
    rfl
  rw [MvPolynomial.eval_eq']
  calc
    _ = ∑ d ∈ box,p.coeff d*∏ i : Fin n,z i^d i := by
      apply Finset.sum_subset hs
      intro d _ hd
      simp [MvPolynomial.notMem_support_iff.mp hd]
    _ = ∑ d : Fin n → Fin B,p.coeff (digits d)*∏ i : Fin n,z i^(d i).val := by
      dsimp only [box]
      rw [Finset.sum_image]
      · rfl
      · intro a _ b _ h
        exact digits_injective h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [coefficient_correct B hB p hp (digits d) (fun i => (d i).isLt)]

#print axioms decoded_eval
end KroneckerCoefficient
