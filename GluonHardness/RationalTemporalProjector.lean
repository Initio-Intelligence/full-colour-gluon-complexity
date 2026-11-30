import GluonHardness.RationalPolarizationFrame

/-! The entrywise physical polarization sum at a rational null momentum. -/
namespace Color.RationalTemporalProjector
open RationalMomentumHeight RationalPolarizationFrame
open scoped BigOperators Matrix

def entry (p : RationalMomentumHeight.Q4) (i j : Fin 4) : ℚ :=
  if i=0 ∨ j=0 then 0 else (if i=j then 1 else 0) - (p i/p 0)*(p j/p 0)

theorem energy_ne {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (hp : p≠0) : p 0≠0 := by
  intro h0
  apply hp
  unfold dot at hn
  rw [h0] at hn
  have h1 : p 1=0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  have h2 : p 2=0 := by nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]
  have h3 : p 3=0 := by nlinarith [sq_nonneg (p 3)]
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

theorem direction_le {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (hp : p≠0) (i : Fin 4) :
    |p i/p 0| ≤ 1 := by
  have he := energy_ne hn hp
  have hu : (p 1/p 0)^2 + (p 2/p 0)^2 + (p 3/p 0)^2 = 1 := by
    field_simp; unfold dot at hn; linear_combination -hn
  have h : (p i/p 0)^2 ≤ 1 := by
    fin_cases i
    · simp [he]
    · change (p 1/p 0)^2 ≤ 1
      nlinarith [sq_nonneg (p 1/p 0),sq_nonneg (p 2/p 0),sq_nonneg (p 3/p 0)]
    · change (p 2/p 0)^2 ≤ 1
      nlinarith [sq_nonneg (p 1/p 0),sq_nonneg (p 2/p 0),sq_nonneg (p 3/p 0)]
    · change (p 3/p 0)^2 ≤ 1
      nlinarith [sq_nonneg (p 1/p 0),sq_nonneg (p 2/p 0),sq_nonneg (p 3/p 0)]
  nlinarith [sq_abs (p i/p 0),abs_nonneg (p i/p 0)]

theorem entry_bounded {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (hp : p≠0) (i j : Fin 4) :
    |entry p i j| ≤ 1 := by
  unfold entry; split
  · norm_num
  by_cases h : i=j
  · subst j
    have hi := direction_le hn hp i
    simp only [ite_true]
    have hs : (p i/p 0)*(p i/p 0) ≤ 1 := by
      nlinarith [mul_self_le_mul_self (abs_nonneg _) hi,sq_abs (p i/p 0)]
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    nlinarith [sq_nonneg (p i/p 0)]
  · simp only [if_neg h,zero_sub,abs_neg,abs_mul]
    simpa using mul_le_mul (direction_le hn hp i) (direction_le hn hp j)
      (abs_nonneg _) (by norm_num : (0:ℚ) ≤ 1)

open RationalScalarHeight in
theorem entry_height {p : RationalMomentumHeight.Q4} {L : ℕ} (hp : Height L p) (i j : Fin 4) :
    Bound (2^(4*L+1)) (entry p i j) := by
  let H := 2^L
  have h (i : Fin 4) : Bound H (p i) := ⟨by exact_mod_cast (hp i).1,(hp i).2⟩
  have hv (i : Fin 4) := RationalScalarHeight.div (h i) (h 0)
  have hb : Bound 1 (if i=j then 1 else 0) := by
    split <;> first | exact one_bound _ le_rfl | exact zero_bound _ le_rfl
  have hx := RationalScalarHeight.sub hb (RationalScalarHeight.mul (hv i) (hv j))
  have hH : 2*(1*((H*H)*(H*H))) = 2^(4*L+1) := by
    simp only [H,pow_add,pow_one,Nat.mul_comm 4 L,pow_mul]; ring
  rw [hH] at hx
  unfold entry; split
  · exact zero_bound _ (Nat.one_le_pow _ _ (by decide))
  · exact hx

open PhysicalPolarizationCompleteness in
theorem sum_outer {p : RationalMomentumHeight.Q4} (hn : dot p p=0) (hp : p≠0) (i j : Fin 4) :
    ∑ a : Fin 2, RationalPolarizationFrame.frame p a i * RationalPolarizationFrame.frame p a j =
      entry p i j := by
  let v := liftQ p
  let e := fun a => liftQ (RationalPolarizationFrame.frame p a)
  have he : v 0≠0 := by change (p 0 : ℝ)≠0; exact_mod_cast energy_ne hn hp
  have ht (a) : e a 0=0 := by change ((RationalPolarizationFrame.frame p a 0 : ℚ) : ℝ)=0; exact_mod_cast (frame_spec hn hp a a).1
  have hor := frame_orthogonal v e (by rw [dot_cast,hn]; norm_num) he
    (fun a => by rw [dot_cast,(frame_spec hn hp a a).2.1]; norm_num)
    (fun a b => by rw [dot_cast,(frame_spec hn hp a b).2.2]; split <;> norm_num)
  have hc := mul_eq_one_comm.mp hor
  have hg (a) : temporalGauge v (e a) = e a := by simp [temporalGauge,ht]
  have hs (s t : Fin 3) :
      e 0 s.succ * e 0 t.succ + (e 1 s.succ * e 1 t.succ +
      (v s.succ / v 0) * (v t.succ / v 0)) = (if s=t then 1 else 0) := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M s t) hc
    change (∑ k, PhysicalPolarizationCompleteness.frame v e k s *
      PhysicalPolarizationCompleteness.frame v e k t) = (if s=t then 1 else 0) at h
    simpa [Fin.sum_univ_succ,PhysicalPolarizationCompleteness.frame,hg,spatial,normal] using h
  have hz (a) := (frame_spec hn hp a a).1
  cases i using Fin.cases with
  | zero => simp [hz,entry]
  | succ s =>
    cases j using Fin.cases with
    | zero => simp [hz,entry]
    | succ t =>
      simp only [entry,Fin.succ_ne_zero,false_or,if_false,Fin.succ_inj,Fin.sum_univ_two]
      have h := hs s t
      dsimp [v,e,liftQ] at h
      by_cases heq : s=t
      · subst t
        simp only [ite_true] at h ⊢
        exact_mod_cast (eq_sub_of_add_eq (by linarith only [h] :
          (RationalPolarizationFrame.frame p 0 s.succ : ℝ)*(RationalPolarizationFrame.frame p 0 s.succ : ℝ) + (RationalPolarizationFrame.frame p 1 s.succ : ℝ)*(RationalPolarizationFrame.frame p 1 s.succ : ℝ) + ((p s.succ : ℝ)/p 0)*((p s.succ : ℝ)/p 0) = 1))
      · simp only [if_neg heq] at h ⊢
        exact_mod_cast (eq_sub_of_add_eq (by linarith only [h] :
          (RationalPolarizationFrame.frame p 0 s.succ : ℝ)*(RationalPolarizationFrame.frame p 0 t.succ : ℝ) + (RationalPolarizationFrame.frame p 1 s.succ : ℝ)*(RationalPolarizationFrame.frame p 1 t.succ : ℝ) + ((p s.succ : ℝ)/p 0)*((p t.succ : ℝ)/p 0) = 0))

end Color.RationalTemporalProjector
