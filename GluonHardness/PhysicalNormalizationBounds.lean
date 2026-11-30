import GluonHardness.PhysicalMHVFloor

namespace Color.PhysicalNormalizationBounds
open PhysicalMHVFloor RationalPolarizationFrame FixedCouplingTreeMagnitude MultiSoftFiniteKinematics

/-- Fixed conventions may introduce a positive factor between opposite
exponentials in the number of legs. -/
def ExponentialScale (f : ℕ → ℝ) (d : ℕ) :=
  ∀ n, 4≤n → ((2:ℝ)^(d*n))⁻¹ ≤ f n ∧ f n ≤ (2:ℝ)^(d*n)

theorem two_incoming_average : ExponentialScale (fun _ => 1/((2*8:ℝ)^2)) 2 := by
  intro n hn
  have h : (2:ℝ)^8≤2^(2*n) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · rw [one_div,show ((2:ℝ)*8)^2=2^8 by norm_num]; exact inv_anti₀ (by norm_num) h
  · exact (by norm_num : (1:ℝ)/(2*8)^2≤1).trans (one_le_pow₀ (by norm_num))

theorem fixed_power (x : ℝ) (hx : 0<x) : ∃ d : ℕ,ExponentialScale (fun n => x^n) d := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (max x x⁻¹) (by norm_num : (1:ℝ)<2)
  refine ⟨d,fun n _ => ?_⟩
  have hu := (le_max_left x x⁻¹).trans hd.le
  have hi := (le_max_right x x⁻¹).trans hd.le
  have hl : ((2:ℝ)^d)⁻¹≤x := by simpa using inv_anti₀ (inv_pos.mpr hx) hi
  rw [pow_mul,←inv_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) hl _,pow_le_pow_left₀ hx.le hu _⟩

theorem rescale {n L C U d : ℕ} {S f : ℝ}
    (low : ((2:ℝ)^(C*n*(L+1)))⁻¹≤S) (high : S≤2^(U*(n+1)^2*(L+1)))
    (lo : ((2:ℝ)^(d*n))⁻¹≤f) (hi : f≤2^(d*n)) :
    ((2:ℝ)^((C+d)*n*(L+1)))⁻¹≤f*S ∧ f*S≤2^((U+d)*(n+1)^2*(L+1)) := by
  have hs : 0≤S := le_trans (by positivity) low
  have hf : 0≤f := le_trans (by positivity) lo
  constructor
  · calc
      _ ≤ ((2:ℝ)^(C*n*(L+1)+d*n))⁻¹ := inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le (d*n*L)]))
      _ = ((2:ℝ)^(d*n))⁻¹*((2:ℝ)^(C*n*(L+1)))⁻¹ := by rw [pow_add,mul_inv_rev]
      _ ≤ _ := mul_le_mul lo low (by positivity) hf
  · calc
      _ ≤ (2:ℝ)^(d*n)*2^(U*(n+1)^2*(L+1)) := mul_le_mul hi high hs (by positivity)
      _ = (2:ℝ)^(d*n+U*(n+1)^2*(L+1)) := (pow_add ..).symm
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        have h1 : n≤(n+1)^2*(L+1) := by nlinarith [Nat.zero_le ((n+1)^2*L)]
        have hh := Nat.mul_le_mul_left d h1
        nlinarith

/-- Lower and upper bounds for the rescaled physical inclusive observable,
uniform in multiplicity, height, root and polarization basis. -/
theorem physical (g : ℂ) (hg : g≠0) (f : ℕ → ℝ) (d : ℕ) (hf : ExponentialScale f d) :
    ∃ C U : ℕ,∀ {m L} (p : Leg m → RationalMomentumHeight.Q4) (E : Leg m → Fin 2 → FourGluonSeed.R4)
      (_ht : ∀ i,RationalMomentumHeight.Height L (p i)) (_hn : ∀ i,RationalMomentumHeight.dot (p i) (p i)=0)
      (r : Leg m),let n := 4+m
      let v := fun i => liftQ (p i)
      AllChannelsNonzero v → (∑ i,v i)=0 → TreeInclusiveBasis.PhysicalBasis v E →
      ((2:ℝ)^(C*n*(L+1)))⁻¹≤f n*helicityNorm g v E r ∧
        f n*helicityNorm g v E r≤2^(U*(n+1)^2*(L+1)) := by
  obtain ⟨C,hC⟩ := rational_floor g hg
  obtain ⟨U,hU⟩ := global_upper g
  refine ⟨C+d,U+d,?_⟩
  intro m L p E ht hn r n v hc hcons hE
  have hv (i) : FourGluonSeed.dot (v i) (v i)=0 := by rw [show v i=liftQ (p i) from rfl,dot_cast,hn]; norm_num
  have hne (i) : p i≠0 := by
    intro h; apply hc.momenta_nonzero hv i; change liftQ (p i)=0; rw [h]; funext j; simp [liftQ]
  exact rescale (hC p E ht r hv hc hcons hE) (hU p ht hn hne E r hcons hc.internal hE)
    (hf n (by dsimp [n]; omega)).1 (hf n (by dsimp [n]; omega)).2

theorem relative {u S f ε : ℝ} (hf : 0≤f) (h : |u-S|≤ε*S) :
    |f*u-f*S|≤ε*(f*S) := by
  rw [←mul_sub,abs_mul,abs_of_nonneg hf,mul_left_comm]; exact mul_le_mul_of_nonneg_left h hf

end Color.PhysicalNormalizationBounds
