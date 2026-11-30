import GluonHardness.FourGluonSeed
import Mathlib.Data.Rat.Cast.CharZero

/-! Denominator and magnitude estimates for the full rational input domain. -/
namespace Color.RationalMomentumHeight
open scoped BigOperators
abbrev Q4 := Fin 4 → ℚ

def dot (p q : Q4) := p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3
def invariant (p q : Q4) := 2*dot p q

def Height (L : ℕ) (p : Q4) : Prop :=
  ∀ i, |(p i).num| ≤ (2 : ℤ)^L ∧ (p i).den ≤ 2^L

def denominator {I : Type*} [Fintype I] (f : I → ℚ) := ∏ i, (f i).den

theorem denominator_pos {I : Type*} [Fintype I] (f : I → ℚ) :
    0 < denominator f := Finset.prod_pos (fun i _ => (f i).den_pos)

theorem denominator_bound {I : Type*} [Fintype I] (f : I → ℚ) (L : ℕ)
    (hd : ∀ i, (f i).den ≤ 2^L) : denominator f ≤ 2^(Fintype.card I*L) := by
  calc
    _ ≤ ∏ _i : I, 2^L := Finset.prod_le_prod' (fun i _ => hd i)
    _ = _ := by simp [← pow_mul, Nat.mul_comm L]

def integralAt (D : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, (D : ℚ)*x = k

theorem integral_coordinate {I : Type*} [Fintype I] (f : I → ℚ) (i : I) :
    integralAt (denominator f) (f i) := by
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  refine ⟨(k : ℤ)*(f i).num, ?_⟩
  have hq := (f i).num_div_den
  have hp : (0 : ℚ) < (f i).den := by exact_mod_cast (f i).den_pos
  change ((∏ j, (f j).den : ℕ) : ℚ)*f i = _
  rw [hk]; push_cast
  have hh := (div_eq_iff hp.ne').mp hq
  rw [hh]; ring

private theorem integral_dot {D E : ℕ} {p q : Q4}
    (hp : ∀ i, integralAt D (p i)) (hq : ∀ i, integralAt E (q i)) :
    integralAt (D*E) (dot p q) := by
  choose a ha using hp
  choose b hb using hq
  refine ⟨a 0*b 0-a 1*b 1-a 2*b 2-a 3*b 3,?_⟩
  push_cast
  simp only [← ha, ← hb, dot]
  ring

private theorem gap {D : ℕ} {x : ℚ} (hx : x≠0) (hd : 0<D) (hi : integralAt D x) :
    1/(D : ℚ) ≤ |x| := by
  obtain ⟨k,h⟩ := hi
  have hp : (0 : ℚ)<D := by exact_mod_cast hd
  have hn : k≠0 := by intro hz; rw [hz,Int.cast_zero] at h; exact (mul_ne_zero hp.ne' hx) h
  have hk : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hn; omega
  have he := congrArg abs h
  rw [abs_mul, abs_of_pos hp] at he
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm, he]
  exact_mod_cast hk

theorem coord_bound {L : ℕ} {p : Q4} (h : Height L p) (i : Fin 4) :
    |p i| ≤ (2 : ℚ)^L := by
  have hp : (1 : ℚ) ≤ (p i).den := by exact_mod_cast (p i).den_pos
  have hn : |((p i).num : ℚ)| ≤ (2 : ℚ)^L := by exact_mod_cast (h i).1
  calc
    |p i| = |((p i).num : ℚ)| / (p i).den := by
      conv_lhs => rw [← (p i).num_div_den]
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (p i).den)]
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hn.trans (le_mul_of_one_le_right (by positivity) hp))

theorem pair_bounds {L : ℕ} {p q : Q4} (hp : Height L p) (hq : Height L q)
    (hne : invariant p q ≠ 0) :
    1/(2 : ℚ)^(8*L) ≤ |invariant p q| ∧ |invariant p q| ≤ 8*(2 : ℚ)^(2*L) := by
  have hD := denominator_bound p L (fun i => (hp i).2)
  have hE := denominator_bound q L (fun i => (hq i).2)
  simp only [Fintype.card_fin] at hD hE
  have hDE : denominator p * denominator q ≤ 2^(8*L) := by
    rw [show 8*L=4*L+4*L by omega,pow_add]; exact Nat.mul_le_mul hD hE
  obtain ⟨k,hk⟩ := integral_dot (integral_coordinate p) (integral_coordinate q)
  have hi : integralAt (denominator p*denominator q) (invariant p q) := by
    refine ⟨2*k,?_⟩
    unfold invariant
    push_cast at hk ⊢
    linear_combination 2*hk
  constructor
  · apply le_trans _ (gap hne (Nat.mul_pos (denominator_pos p) (denominator_pos q)) hi)
    apply one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos (denominator_pos p) (denominator_pos q))
    exact_mod_cast hDE
  · have hh (i : Fin 4) : |p i*q i| ≤ (2 : ℚ)^(2*L) := by
      rw [abs_mul, two_mul, pow_add]
      exact mul_le_mul (coord_bound hp i) (coord_bound hq i) (abs_nonneg _) (by positivity)
    have hsub (a b : ℚ) : |a-b| ≤ |a|+|b| := abs_sub _ _
    unfold invariant dot
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ)<2)]
    linarith [hh 0,hh 1,hh 2,hh 3,hsub (p 0*q 0) (p 1*q 1),
      hsub (p 0*q 0-p 1*q 1) (p 2*q 2), hsub (p 0*q 0-p 1*q 1-p 2*q 2) (p 3*q 3)]

/-- One denominator works for every subset at once. Its square suffices for
the Lorentz square of every partial sum of momenta. -/
theorem subset_bounds {n L : ℕ} (p : Fin n → Q4) (hp : ∀ j, Height L (p j)) :
    ∃ D : ℕ, 0<D ∧ D≤2^(4*n*L) ∧
      ∀ S : Finset (Fin n), let P : Q4 := ∑ j ∈ S, p j
        (∀ i, |P i| ≤ n*(2 : ℚ)^L) ∧
        (dot P P ≠ 0 → 1/(2 : ℚ)^(8*n*L) ≤ |dot P P|) := by
  let f : Fin n × Fin 4 → ℚ := fun x => p x.1 x.2
  let D := denominator f
  have hd := denominator_pos f
  have hD : D ≤ 2^(4*n*L) := by
    simpa [D, Nat.mul_comm n 4] using denominator_bound f L (fun x => (hp x.1 x.2).2)
  refine ⟨D,hd,hD,?_⟩
  intro S
  dsimp only
  have hs (i : Fin 4) : integralAt D ((∑ j ∈ S,p j) i) := by
    have hh (j : Fin n) := integral_coordinate f (j,i)
    choose a ha using hh
    refine ⟨∑ j ∈ S,a j,?_⟩
    simp only [Finset.sum_apply, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => ha j)
  constructor
  · intro i
    rw [Finset.sum_apply]
    calc
      _ ≤ ∑ j ∈ S, |p j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S,(2 : ℚ)^L := Finset.sum_le_sum (fun j _ => coord_bound (hp j) i)
      _ ≤ _ := by simp; simpa using S.card_le_univ
  · intro hn
    apply le_trans _ (gap hn (Nat.mul_pos hd hd) (integral_dot hs hs))
    apply one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hd hd)
    have hsq := Nat.mul_le_mul hD hD
    rw [← pow_add,show 4*n*L+4*n*L=8*n*L by ring] at hsq
    exact_mod_cast hsq

#print axioms pair_bounds
#print axioms subset_bounds
end Color.RationalMomentumHeight
