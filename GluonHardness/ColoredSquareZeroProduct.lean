import GluonHardness.ColoredSquareZeroBasis
import GluonHardness.ColoredRegisterSchedule

noncomputable section
namespace ColoredSquareZeroProduct
open Finset hiding restrict
open ColoredSquareZeroBasis ColoredArrayConvolution ColoredRankedConvolution ColoredTransformTable
open MvPolynomial hiding support
variable {q m : ℕ} {R : Type} [CommRing R]

private def bit (v : Option (Fin q)) (a : Fin q) : ℕ := if v=some a then 1 else 0
private theorem bits_injective {v w : Option (Fin q)} (h : ∀ a,bit v a=bit w a) : v=w := by
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some a => simpa [bit] using h a
  | some a => simpa [bit,eq_comm] using h a

private theorem local_sum {u v w : Option (Fin q)} :
    (∀ a,bit u a+bit v a=bit w a) ↔
      (u=none ∧ v=w) ∨ (u=w ∧ v=none) := by
  constructor
  · intro h
    cases u with
    | none =>
      exact Or.inl ⟨rfl,bits_injective (fun a => by simpa [bit] using h a)⟩
    | some a =>
      have ha := h a
      have hw : w=some a := by
        by_contra hn
        simp [bit,hn] at ha
      subst w
      refine Or.inr ⟨rfl,?_⟩
      apply bits_injective
      intro b
      have hb := h b
      simp [bit] at hb ⊢
      exact hb
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [bit]

theorem power_sum (x y z : Word q m) :
    power y+power z=power x ↔ below y x ∧ z=restrict x (support x \ support y) := by
  have hlocal : power y+power z=power x ↔
      ∀ i,(y i=none ∧ z i=x i) ∨ (y i=x i ∧ z i=none) := by
    constructor
    · intro he i
      apply local_sum.mp
      intro a
      exact DFunLike.congr_fun he (i,a)
    · intro h
      ext ⟨i,b⟩
      exact local_sum.mpr (h i) b
  rw [hlocal]
  constructor
  · intro h
    refine ⟨fun i => (h i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),?_⟩
    funext i
    rcases h i with ⟨hy,hz⟩ | ⟨hy,hz⟩ <;> simp [support,restrict,hy,hz]
  · rintro ⟨h,rfl⟩ i
    rcases h i with hy | hy
    · left; simp [hy,support,restrict]; tauto
    · right; simp [hy,support,restrict]

theorem coefficient_mul (f g : Word q m → R) (x : Word q m) :
    (expand f*expand g).coeff (power x)=
      ∑ s ∈ (support x).powerset,f (restrict x s)*g (restrict x (support x \ s)) := by
  classical
  simp only [expand,Finset.sum_mul,Finset.mul_sum,monomial_mul_monomial,coeff_sum,coeff_monomial]
  simp_rw [power_sum,ite_and]
  rw [Finset.sum_comm]
  simp only [←Finset.ite_sum_zero,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [←sum_filter, sum_subtype _ (p:=fun y => below y x) (by simp),
    sum_subtype _ (p:=fun s => s⊆support x) (by simp)]
  have h := (intervalEquiv x).symm.sum_comp (fun y => f y.val * g (restrict x (support x \ support y.val)))
  apply h.symm.trans
  apply sum_congr rfl
  intro s _
  congr 2
  have he := congrArg Subtype.val ((intervalEquiv x).apply_symm_apply s)
  exact congrArg (fun u => restrict x (support x \ u)) he

theorem quotient_product (a b : Table R q m) :
    Ideal.Quotient.mk (relations m q R) (expand (read m (convolution a b).result)) =
      Ideal.Quotient.mk _ (expand (read m a)) * Ideal.Quotient.mk _ (expand (read m b)) := by
  rw [←map_mul,quotient_eq]
  intro x
  rw [coeff_expand,coefficient_mul,convolution_correct]

theorem basis_size : Fintype.card (Word q m)=(q+1)^m := by simp [Word]

end ColoredSquareZeroProduct
