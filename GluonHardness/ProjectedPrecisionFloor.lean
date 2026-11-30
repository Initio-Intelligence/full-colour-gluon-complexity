import GluonHardness.ColorProjectionBound

/-! Dyadic lower bound on the explicit projected DDM/Parke–Taylor expression
at every regular rational input, including fixed complex coupling. -/
noncomputable section
namespace Color.ProjectedPrecisionFloor
open RationalMomentumHeight RationalPolarizationFrame
open ProjectedParkeTaylor RealNullSpinors SpinorEikonal

def pair {ι : Type*} (p : ι → RationalMomentumHeight.Q4) (i j : ι) : ℝ := |((invariant (p i) (p j) : ℚ) : ℝ)|

private theorem real_pair {ι : Type*} (p : ι → RationalMomentumHeight.Q4) (i j : ι) :
    |2*FourGluonSeed.dot (liftQ (p i)) (liftQ (p j))| = pair p i j := by
  rw [dot_cast]
  simp [pair,invariant]

private theorem pair_estimate {ι : Type*} {L : ℕ} (p : ι → RationalMomentumHeight.Q4) (ht : ∀ i,Height L (p i))
    (i j : ι) (hn : invariant (p i) (p j)≠0) :
    ((2:ℝ)^(8*L))⁻¹ ≤ pair p i j ∧ pair p i j ≤ 2^(3+2*L) := by
  obtain ⟨lo,hi⟩ := pair_bounds (ht i) (ht j) hn
  constructor
  · have h := (Rat.cast_le (K := ℝ)).mpr lo
    push_cast at h
    simpa only [pair,one_div] using h
  · unfold pair; rw [pow_add]; norm_num; exact_mod_cast hi

private theorem product_estimate {ι : Type*} (f : ι → ℝ) {M : ℝ} (hM : 0≤M)
    (l : List ι) (hf : ∀ j∈l, 0<f j ∧ f j ≤ M) :
    0 < (l.map f).prod ∧ (l.map f).prod ≤ M^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hf a (by simp)
    obtain ⟨h₁,h₂⟩ := ih (fun j hj => hf j (by simp [hj]))
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact ⟨mul_pos ha.1 h₁,mul_le_mul ha.2 h₂ h₁.le hM⟩

theorem projected_floor_at (g : ℂ) (k : ℕ) (hgk : ((2:ℝ)^k)⁻¹ ≤ Complex.normSq g) :
    ∀ {ι : Type*} (L : ℕ) (p : ι → RationalMomentumHeight.Q4) (_ht : ∀ i,Height L (p i))
      (_regular : ∀ i j,i≠j → invariant (p i) (p j)≠0)
      (s : ι → Spinor) (sgn : ι → ℝ) (_hs : ∀ i,sgn i=1 ∨ sgn i= -1)
      (_hp : ∀ i,liftQ (p i)=sgn i • momentumOf (s i))
      (a b : ι) (l : List ι) (_ab : a≠b) (_al : a∉l) (_bl : b∉l) (_hl : l.Nodup),
      ((2:ℝ)^((k+20)*(l.length+2)*(L+1)))⁻¹ ≤ Complex.normSq (projected g s a b l) := by
  have hg' : 0 < Complex.normSq g := lt_of_lt_of_le (by positivity) hgk
  intro ι L p ht regular s sgn hs hp a b l ab al bl hl
  have reg (i j : ι) (hij : i≠j) : angle s i j ≠ 0 := by
    intro hz
    have h := signed_bracket_normSq (hs i) (hs j) (hp i) (hp j)
    change Complex.normSq (angle s i j) = _ at h
    rw [hz,map_zero,real_pair] at h
    have := (pair_estimate p ht i j (regular i j hij)).1
    linarith [show 0<((2:ℝ)^(8*L))⁻¹ by positivity]
  rw [norm_eq_invariants g s (fun i => liftQ (p i)) sgn hs hp a b l reg ab al bl hl]
  simp only [real_pair]
  have lower := (pair_estimate p ht a b (regular a b ab)).1
  have side (j : ι) (hj : j∈l) : 0<pair p a j*pair p j b ∧
      pair p a j*pair p j b ≤ (2:ℝ)^(6+4*L) := by
    have u := pair_estimate p ht a j (regular a j (fun h => al (h ▸ hj)))
    have v := pair_estimate p ht j b (regular j b (fun h => bl (h ▸ hj)))
    have hpos : 0 < ((2:ℝ)^(8*L))⁻¹ := by positivity
    rw [show 6+4*L=(3+2*L)+(3+2*L) by omega,pow_add]
    exact ⟨mul_pos (hpos.trans_le u.1) (hpos.trans_le v.1),
      mul_le_mul u.2 v.2 (abs_nonneg _) (by positivity)⟩
  obtain ⟨hp₁,hp₂⟩ := product_estimate _ (by positivity) l side
  let E := k*l.length + 8*L*(l.length+2) + (6+4*L)*l.length
  have he : E ≤ (k+20)*(l.length+2)*(L+1) := by
    dsimp only [E]
    nlinarith [Nat.zero_le (k*l.length*L),Nat.zero_le (k*L),Nat.zero_le (L*l.length)]
  have hn : (((2:ℝ)^k)⁻¹)^l.length * (((2:ℝ)^(8*L))⁻¹)^(l.length+2) ≤
      2^l.length * Complex.normSq g^l.length * pair p a b^(l.length+2) := by
    apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) lower _) (by positivity) (by positivity)
    calc
      _ ≤ Complex.normSq g^l.length := pow_le_pow_left₀ (by positivity) hgk _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ((2:ℝ)^E)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) he)
    _ = (((2:ℝ)^k)⁻¹)^l.length * (((2:ℝ)^(8*L))⁻¹)^(l.length+2) /
        (((2:ℝ)^(6+4*L))^l.length) := by
          simp only [E,pow_add,pow_mul,mul_inv_rev,div_eq_mul_inv,inv_pow]; ring
    _ ≤ _ := div_le_div₀ (by unfold pair; positivity) hn hp₁ hp₂

theorem projected_floor (g : ℂ) (hg : g≠0) :
    ∃ C : ℕ, ∀ {ι : Type*} (L : ℕ) (p : ι → RationalMomentumHeight.Q4) (_ht : ∀ i,Height L (p i))
      (_regular : ∀ i j,i≠j → invariant (p i) (p j)≠0)
      (s : ι → Spinor) (sgn : ι → ℝ) (_hs : ∀ i,sgn i=1 ∨ sgn i= -1)
      (_hp : ∀ i,liftQ (p i)=sgn i • momentumOf (s i))
      (a b : ι) (l : List ι) (_ab : a≠b) (_al : a∉l) (_bl : b∉l) (_hl : l.Nodup),
      ((2:ℝ)^(C*(l.length+2)*(L+1)))⁻¹ ≤ Complex.normSq (projected g s a b l) := by
  have hg' : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Complex.normSq g)⁻¹ (by norm_num : (1:ℝ)<2)
  have hgk : ((2:ℝ)^k)⁻¹ ≤ Complex.normSq g := by
    simpa using inv_anti₀ (inv_pos.mpr hg') hk.le
  exact ⟨k+20,projected_floor_at g k hgk⟩

end Color.ProjectedPrecisionFloor
