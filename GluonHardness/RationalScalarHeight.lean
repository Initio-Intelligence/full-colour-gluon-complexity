import GluonHardness.RationalMomentumHeight

/-! Reduced numerator and denominator bounds for the rational operations
used when preparing external wavefunctions. -/
namespace Color.RationalScalarHeight

def Bound (H : ℕ) (q : ℚ) := |q.num| ≤ (H : ℤ) ∧ q.den ≤ H

theorem mono {H K : ℕ} {x : ℚ} (h : Bound H x) (hk : H ≤ K) : Bound K x :=
  ⟨h.1.trans (by exact_mod_cast hk), h.2.trans hk⟩

theorem one_bound (H : ℕ) (h : 1 ≤ H) : Bound H 1 := by
  simp [Bound]; exact_mod_cast h

theorem zero_bound (H : ℕ) (h : 1 ≤ H) : Bound H 0 := by simpa [Bound] using h

theorem repr_bound {n d : ℤ} (hd : d≠0) {H : ℕ} (hn : |n|≤(H : ℤ)) (he : |d|≤(H : ℤ)) :
    Bound H ((n : ℚ)/d) := by
  obtain ⟨c,h1,h2⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n hd
  have hc : c≠0 := fun h => hd (by simpa [h] using h2)
  have hc1 : 1≤|c| := by have := abs_pos.mpr hc; omega
  rw [h1,abs_mul] at hn
  rw [h2,abs_mul,abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((n : ℚ)/d).den)] at he
  constructor
  · exact (le_mul_of_one_le_left (abs_nonneg _) hc1).trans hn
  · exact_mod_cast (le_mul_of_one_le_left (by positivity) hc1).trans he

theorem mul {H K : ℕ} {x y : ℚ} (hx : Bound H x) (hy : Bound K y) :
    Bound (H*K) (x*y) := by
  have he : (x.den : ℤ)*y.den≠0 := by positivity
  have h := repr_bound (n := x.num*y.num) (H := H*K) he
  push_cast at h
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
    abs_of_nonneg (Int.natCast_nonneg _)] at h
  have hh := h (mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity))
    (by exact_mod_cast Nat.mul_le_mul hx.2 hy.2)
  convert hh using 1
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  field_simp <;> ring

theorem sub {H K : ℕ} {x y : ℚ} (hx : Bound H x) (hy : Bound K y) :
    Bound (2*(H*K)) (x-y) := by
  have he : (x.den : ℤ)*y.den≠0 := by positivity
  have h := repr_bound (n := x.num*y.den-y.num*x.den) (H := 2*(H*K)) he
  push_cast at h
  have hx' : (x.den : ℤ) ≤ H := by exact_mod_cast hx.2
  have hy' : (y.den : ℤ) ≤ K := by exact_mod_cast hy.2
  have hd : |(x.den : ℤ)*y.den|≤(H : ℤ)*K := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul hx.2 hy.2
  have hh := h (by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
    linarith [mul_le_mul hx.1 hy' (Int.natCast_nonneg _) (Int.natCast_nonneg _),
      mul_le_mul hy.1 hx' (Int.natCast_nonneg _) (Int.natCast_nonneg _)]) (hd.trans (by nlinarith [show (0 : ℤ)≤(H : ℤ)*K by positivity]))
  convert hh using 1
  conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  field_simp <;> ring

theorem neg {H : ℕ} {x : ℚ} (hx : Bound H x) : Bound H (-x) := by
  simpa [Bound] using hx

theorem inv {H : ℕ} {x : ℚ} (hx : Bound H x) : Bound H x⁻¹ := by
  by_cases hz : x=0
  · simpa [hz] using hx
  have hn : x.num ≠ 0 := by simpa using hz
  have hh := repr_bound (n := (x.den : ℤ)) (d := x.num) hn
    (H := H) (by simpa using (show (x.den : ℤ)≤H by exact_mod_cast hx.2)) hx.1
  convert hh using 1
  conv_lhs => rw [← Rat.num_div_den x]
  simp [inv_div]

theorem div {H K : ℕ} {x y : ℚ} (hx : Bound H x) (hy : Bound K y) :
    Bound (H*K) (x/y) := by rw [div_eq_mul_inv]; exact mul hx (inv hy)

end Color.RationalScalarHeight
