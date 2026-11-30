import GluonHardness.ColoredArrayConvolution
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Normal forms in the quotient by products of two generators at the
same coordinate, including two copies of the same generator. -/
noncomputable section
namespace ColoredSquareZeroBasis
open Finset MvPolynomial ColoredArrayConvolution
variable {q m : ℕ} {R : Type} [CommRing R]
abbrev Slot (m q : ℕ) := Fin m × Fin q
abbrev Power (m q : ℕ) := Slot m q →₀ ℕ
abbrev Poly (m q : ℕ) (R : Type) [CommRing R] := MvPolynomial (Slot m q) R

def oneAt (i : Fin m) (a : Fin q) : Power m q := Finsupp.single (i,a) 1
def collision (d : Power m q) : Prop := ∃ i a b,oneAt i a+oneAt i b ≤ d
def relations (m q : ℕ) (R : Type) [CommRing R] : Ideal (Poly m q R) :=
  Ideal.span ((fun d => monomial d (1:R)) '' {d | ∃ i a b,d=oneAt i a+oneAt i b})

theorem relations_eq : relations m q R=Ideal.span {p | ∃ (i : Fin m) (a b : Fin q),
    p=(X (i,a):Poly m q R)*X (i,b)} := by
  unfold relations
  congr 1
  ext p
  constructor
  · rintro ⟨d,⟨i,a,b,rfl⟩,rfl⟩
    exact ⟨i,a,b,by simp [X,oneAt]⟩
  · rintro ⟨i,a,b,rfl⟩
    exact ⟨_,⟨i,a,b,rfl⟩,by simp [X,oneAt]⟩

theorem mem_relations (p : Poly m q R) : p∈relations m q R ↔ ∀ d∈p.support,collision d := by
  unfold relations
  rw [mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    obtain ⟨e,⟨i,a,b,rfl⟩,he⟩ := h d hd
    exact ⟨i,a,b,he⟩
  · intro h d hd
    obtain ⟨i,a,b,he⟩ := h d hd
    exact ⟨_,⟨i,a,b,rfl⟩,he⟩

def power (x : Word q m) : Power m q :=
  Finsupp.equivFunOnFinite.symm (fun t => if x t.1=some t.2 then 1 else 0)
@[simp] theorem power_apply (x : Word q m) (i : Fin m) (a : Fin q) :
    power x (i,a) = if x i=some a then 1 else 0 := rfl

theorem power_injective : Function.Injective (power (q:=q) (m:=m)) := by
  intro x y he
  funext i
  cases hx : x i with
  | none =>
    cases hy : y i with
    | none => rfl
    | some b => have h := DFunLike.congr_fun he (i,b); simp [hx,hy] at h
  | some a =>
    have h := DFunLike.congr_fun he (i,a)
    simpa [hx,eq_comm] using h

theorem good_power (x : Word q m) : ¬collision (power x) := by
  rintro ⟨i,a,b,h⟩
  have ha := h (i,a)
  have hb := h (i,b)
  by_cases he : a=b
  · subst b; simp [oneAt] at ha
    split at ha <;> omega
  · simp [oneAt,he,Ne.symm he] at ha hb
    split at ha <;> split at hb <;> simp_all

private theorem pair_le (d : Power m q) (i : Fin m) (a b : Fin q)
    (ha : 0<d (i,a)) (hb : 0<d (i,b)) (hr : a=b → 2≤d (i,a)) :
    oneAt i a+oneAt i b ≤ d := by
  rintro ⟨j,c⟩
  simp only [oneAt,Finsupp.add_apply,Finsupp.single_apply,Prod.mk.injEq]
  split_ifs <;> grind

theorem exists_power (d : Power m q) (h : ¬collision d) : ∃ x,power x=d := by
  classical
  let x : Word q m := fun i => if hh : ∃ a,0<d (i,a) then some hh.choose else none
  refine ⟨x,?_⟩
  ext ⟨i,a⟩
  by_cases he : ∃ b,0<d (i,b)
  · have hb := he.choose_spec
    have hlt : d (i,he.choose)<2 := by
      by_contra! hn
      exact h ⟨i,he.choose,he.choose,pair_le d i _ _ hb hb (fun _ => hn)⟩
    by_cases ha : he.choose=a
    · simp [x,he,←ha]; omega
    · have hz : d (i,a)=0 := by
        by_contra! hn
        exact h ⟨i,he.choose,a,pair_le d i _ _ hb (by omega) (fun he => (ha he).elim)⟩
      simp [x,he,ha,hz]
  · have hz : d (i,a)=0 := by by_contra! hn; exact he ⟨a,by omega⟩
    simp [x,he,hz]

theorem mem_iff_coeff (p : Poly m q R) : p∈relations m q R ↔ ∀ x,p.coeff (power x)=0 := by
  rw [mem_relations]
  constructor
  · intro h x
    by_contra hh
    exact good_power x (h _ (mem_support_iff.mpr hh))
  · intro h d hd
    by_contra hh
    obtain ⟨x,rfl⟩ := exists_power d hh
    exact mem_support_iff.mp hd (h x)

def expand (f : Word q m → R) : Poly m q R := ∑ x, monomial (power x) (f x)
@[simp] theorem coeff_expand (f : Word q m → R) (x : Word q m) : (expand f).coeff (power x)=f x := by
  simp [expand,coeff_monomial,power_injective.eq_iff]

theorem quotient_eq (p t : Poly m q R) :
    Ideal.Quotient.mk (relations m q R) p = Ideal.Quotient.mk (relations m q R) t ↔
      ∀ x,p.coeff (power x)=t.coeff (power x) := by
  rw [Ideal.Quotient.eq,mem_iff_coeff]
  simp [sub_eq_zero]

/-- Unique coefficient table in the quotient, indexed by the colored words. -/
def basisCoordinates : (Poly m q R ⧸ relations m q R) ≃ (Word q m → R) where
  toFun := Quotient.lift (fun p : Poly m q R => fun x => p.coeff (power x)) (by
    intro p t h
    exact funext ((quotient_eq p t).mp (Quotient.sound h)))
  invFun f := Ideal.Quotient.mk _ (expand f)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ p => exact (quotient_eq _ _).mpr (by intro x; exact coeff_expand _ _)
  right_inv f := by funext x; exact coeff_expand f x

end ColoredSquareZeroBasis
