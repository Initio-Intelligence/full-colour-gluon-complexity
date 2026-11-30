import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Rational Minkowski recoil

An algebraic component of the physical soft-coefficient construction of the accompanying paper.
No scattering-amplitude or soft-factorization theorem is assumed here.
-/

namespace PhysicalKinematics

abbrev Q4 := Fin 4 → ℚ

/-- The metric has signature (+---). -/
def dot (p q : Q4) : ℚ :=
  p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3

def normSq (p : Q4) : ℚ := dot p p

def IsNull (p : Q4) : Prop := normSq p = 0

def IsFuture (p : Q4) : Prop := 0 < p 0

def IsFutureTimelike (p : Q4) : Prop := IsFuture p ∧ 0 < normSq p

@[simp] theorem dot_comm (p q : Q4) : dot p q = dot q p := by
  unfold dot
  ring

@[simp] theorem dot_smul_left (a : ℚ) (p q : Q4) :
    dot (a • p) q = a * dot p q := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] theorem dot_smul_right (a : ℚ) (p q : Q4) :
    dot p (a • q) = a * dot p q := by
  rw [dot_comm, dot_smul_left, dot_comm q p]

@[simp] theorem dot_add_left (p q r : Q4) :
    dot (p + q) r = dot p r + dot q r := by
  simp only [dot, Pi.add_apply]
  ring

@[simp] theorem dot_add_right (p q r : Q4) :
    dot p (q + r) = dot p q + dot p r := by
  rw [dot_comm, dot_add_left, dot_comm q p, dot_comm r p]

@[simp] theorem normSq_smul (a : ℚ) (p : Q4) :
    normSq (a • p) = a ^ 2 * normSq p := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

theorem normSq_sub (p q : Q4) :
    normSq (p - q) = normSq p - 2 * dot p q + normSq q := by
  simp only [normSq, dot, Pi.sub_apply]
  ring

/-- The first recoiling incoming momentum. -/
def recoil1 (Q ell : Q4) : Q4 := (normSq Q / (2 * dot Q ell)) • ell

/-- The second recoiling incoming momentum. -/
def recoil2 (Q ell : Q4) : Q4 := Q - recoil1 Q ell

theorem recoil_conservation (Q ell : Q4) : recoil1 Q ell + recoil2 Q ell = Q := by
  unfold recoil2
  abel

theorem recoil1_null (Q ell : Q4) (h : IsNull ell) : IsNull (recoil1 Q ell) := by
  unfold IsNull recoil1
  rw [normSq_smul, h, mul_zero]

theorem recoil2_null (Q ell : Q4) (hnull : IsNull ell) (hden : dot Q ell ≠ 0) :
    IsNull (recoil2 Q ell) := by
  unfold IsNull recoil2
  rw [normSq_sub, recoil1_null Q ell hnull]
  simp only [recoil1, dot_smul_right]
  field_simp [hden]
  ring

/-- The fixed rational null direction used for the incoming recoil. -/
def ell : Q4 := ![1, 0, 1, 0]

def hard3 : Q4 := ![1, 1, 0, 0]
def hard4 : Q4 := ![1, -1, 0, 0]
def seedIncoming2 : Q4 := ![1, 0, -1, 0]

@[simp] theorem ell_null : IsNull ell := by
  norm_num [IsNull, normSq, dot, ell, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
@[simp] theorem ell_future : IsFuture ell := by norm_num [IsFuture, ell]
@[simp] theorem dot_ell (Q : Q4) : dot Q ell = Q 0 - Q 2 := by
  simp [dot, ell]

/-- A future timelike vector has strictly positive pairing with this fixed ell. -/
theorem timelike_dot_ell_pos (Q : Q4) (h : IsFutureTimelike Q) : 0 < dot Q ell := by
  rcases h with ⟨ht, hn⟩
  change 0 < Q 0 at ht
  unfold normSq dot at hn
  rw [dot_ell]
  by_contra hh
  have hle : Q 0 ≤ Q 2 := by linarith
  have hs := mul_self_le_mul_self (le_of_lt ht) hle
  nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 3)]

theorem recoil1_future (Q : Q4) (h : IsFutureTimelike Q) :
    IsFuture (recoil1 Q ell) := by
  have hd := timelike_dot_ell_pos Q h
  change 0 < (normSq Q / (2 * dot Q ell)) * ell 0
  norm_num only [ell, Matrix.cons_val_zero, mul_one]
  exact div_pos h.2 (mul_pos (by norm_num) hd)

theorem recoil2_future (Q : Q4) (h : IsFutureTimelike Q) :
    IsFuture (recoil2 Q ell) := by
  have hd := timelike_dot_ell_pos Q h
  rw [dot_ell] at hd
  have hden : 0 < 2 * (Q 0 - Q 2) := mul_pos (by norm_num) hd
  have hsq : 0 < (Q 0 - Q 2) ^ 2 := sq_pos_of_pos hd
  change 0 < Q 0 - (normSq Q / (2 * dot Q ell)) * ell 0
  simp only [show ell 0 = 1 from rfl, mul_one, dot_ell]
  apply sub_pos.mpr
  apply (div_lt_iff₀ hden).mpr
  unfold normSq dot
  nlinarith [sq_nonneg (Q 1), sq_nonneg (Q 3)]

/-- Conservation and future nullness of the rational recoil in the candidate's geometry. -/
theorem physical_recoil (Q : Q4) (h : IsFutureTimelike Q) :
    IsNull (recoil1 Q ell) ∧ IsNull (recoil2 Q ell) ∧
    IsFuture (recoil1 Q ell) ∧ IsFuture (recoil2 Q ell) ∧
    recoil1 Q ell + recoil2 Q ell = Q := by
  exact ⟨recoil1_null Q ell ell_null,
    recoil2_null Q ell ell_null (ne_of_gt (timelike_dot_ell_pos Q h)),
    recoil1_future Q h, recoil2_future Q h, recoil_conservation Q ell⟩

theorem seed_recoil1 : recoil1 (hard3 + hard4) ell = ell := by
  ext i
  fin_cases i <;> norm_num [recoil1, normSq, dot, hard3, hard4, ell, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

theorem seed_recoil2 : recoil2 (hard3 + hard4) ell = seedIncoming2 := by
  rw [recoil2, seed_recoil1]
  ext i
  fin_cases i <;> norm_num [hard3, hard4, ell, seedIncoming2]

/-- The rational parametrization of soft directions in the candidate. -/
def direction (x y : ℚ) : Q4 := ![1 + x^2 + y^2, 2*x, 2*y, 1-x^2-y^2]

theorem direction_null (x y : ℚ) : IsNull (direction x y) := by
  change (1+x^2+y^2)*(1+x^2+y^2) - (2*x)*(2*x) - (2*y)*(2*y) -
    (1-x^2-y^2)*(1-x^2-y^2) = 0
  ring

theorem direction_future (x y : ℚ) : IsFuture (direction x y) := by
  change 0 < 1 + x^2 + y^2
  positivity

theorem direction_pair (x y u v : ℚ) :
    dot (direction x y) (direction u v) = 2 * ((x-u)^2 + (y-v)^2) := by
  change (1+x^2+y^2)*(1+u^2+v^2) - (2*x)*(2*u) - (2*y)*(2*v) -
    (1-x^2-y^2)*(1-u^2-v^2) = 2*((x-u)^2+(y-v)^2)
  ring

/-- Two null vectors with nonnegative time components have nonnegative pairing.
The proof is the three-dimensional Lagrange identity over the rationals. -/
theorem null_dot_nonneg (p q : Q4) (hp : IsNull p) (hq : IsNull q)
    (hpt : 0 ≤ p 0) (hqt : 0 ≤ q 0) : 0 ≤ dot p q := by
  have hp2 : (p 0)^2 = (p 1)^2 + (p 2)^2 + (p 3)^2 := by
    unfold IsNull normSq dot at hp
    nlinarith
  have hq2 : (q 0)^2 = (q 1)^2 + (q 2)^2 + (q 3)^2 := by
    unfold IsNull normSq dot at hq
    nlinarith
  let a := p 0 * q 0
  let b := p 1*q 1 + p 2*q 2 + p 3*q 3
  have ha : 0 ≤ a := mul_nonneg hpt hqt
  have hid : a^2 - b^2 =
      (p 1*q 2-p 2*q 1)^2 + (p 1*q 3-p 3*q 1)^2 +
      (p 2*q 3-p 3*q 2)^2 := by
    dsimp [a, b]
    rw [mul_pow, hp2, hq2]
    ring
  have hab : 0 ≤ a^2 - b^2 := by
    rw [hid]
    positivity
  have h : b ≤ a := by
    by_contra hh
    have hs := mul_self_lt_mul_self ha (lt_of_not_ge hh)
    nlinarith
  unfold dot
  dsimp [a, b] at h
  linarith

@[simp] theorem normSq_neg (p : Q4) : normSq (-p) = normSq p := by
  simp only [normSq, dot, Pi.neg_apply]
  ring

/-- The one-incoming channel argument, expressed in terms of the two outgoing
subset sums. Strict pair separation supplies the two strict dot inequalities. -/
theorem mixed_channel_nonzero (p q K Kc : Q4)
    (hp : IsNull p) (hq : IsNull q) (hpt : IsFuture p) (hqt : IsFuture q)
    (hc : p + q = K + Kc) (hK : 0 < dot p K) (hKc : 0 < dot q Kc) :
    normSq (p - K) ≠ 0 := by
  intro hr
  have hrnull : IsNull (p-K) := hr
  by_cases ht : 0 ≤ (p-K) 0
  · have hn := null_dot_nonneg p (p-K) hp hrnull (le_of_lt hpt) ht
    have he : dot p p = dot p K + dot p (p-K) := by
      simp only [dot, Pi.sub_apply]
      ring
    change dot p p = 0 at hp
    linarith
  · have ht' : 0 ≤ (-(p-K)) 0 := by
      change 0 ≤ -((p-K) 0)
      linarith
    have hn' : IsNull (-(p-K)) := by
      unfold IsNull
      rw [normSq_neg]
      exact hr
    have hn := null_dot_nonneg q (-(p-K)) hq hn' (le_of_lt hqt) ht'
    have heq : q = Kc + (-(p-K)) := by
      calc
        q = (p+q)-p := by abel
        _ = (K+Kc)-p := by rw [hc]
        _ = Kc + (-(p-K)) := by abel
    have he : dot q q = dot q Kc + dot q (-(p-K)) := by
      calc
        dot q q = dot q (Kc + (-(p-K))) := congrArg (dot q) heq
        _ = dot q Kc + dot q (-(p-K)) := dot_add_right q Kc (-(p-K))
    change dot q q = 0 at hq
    linarith

open scoped BigOperators

@[simp] theorem dot_sum_right {ι : Type*} (s : Finset ι) (p : Q4) (v : ι → Q4) :
    dot p (∑ i ∈ s, v i) = ∑ i ∈ s, dot p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp] theorem dot_sum_left {ι : Type*} (s : Finset ι) (p : Q4) (v : ι → Q4) :
    dot (∑ i ∈ s, v i) p = ∑ i ∈ s, dot (v i) p := by
  rw [dot_comm, dot_sum_right]
  apply Finset.sum_congr rfl
  intro i hi
  exact dot_comm p (v i)

/-- Any sum with nonnegative pair products and one positive pair has positive square. -/
theorem sum_normSq_pos {ι : Type*} (s : Finset ι) (v : ι → Q4)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ dot (v i) (v j))
    (hp : ∃ i ∈ s, ∃ j ∈ s, 0 < dot (v i) (v j)) :
    0 < normSq (∑ i ∈ s, v i) := by
  unfold normSq
  rw [dot_sum_left]
  simp only [dot_sum_right]
  apply Finset.sum_pos'
  · intro i hi
    exact Finset.sum_nonneg (fun j hj => hn i hi j hj)
  · obtain ⟨i, hi, j, hj, hp⟩ := hp
    exact ⟨i, hi, Finset.sum_pos' (fun j hj => hn i hi j hj) ⟨j, hj, hp⟩⟩

/-- Any finite sum of future null vectors has nonnegative square. -/
theorem future_null_sum_normSq_nonneg {ι : Type*} (s : Finset ι) (v : ι → Q4)
    (hn : ∀ i ∈ s, IsNull (v i)) (ht : ∀ i ∈ s, IsFuture (v i)) :
    0 ≤ normSq (∑ i ∈ s, v i) := by
  unfold normSq
  rw [dot_sum_left]
  simp only [dot_sum_right]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact null_dot_nonneg (v i) (v j) (hn i hi) (hn j hj)
    (le_of_lt (ht i hi)) (le_of_lt (ht j hj))

/-- Adding any finite set of future null outgoing momenta to the fixed two-leg
hard seed gives a future timelike total momentum, without a smallness condition. -/
theorem seed_total_future_timelike {ι : Type*} (s : Finset ι) (v : ι → Q4)
    (hn : ∀ i ∈ s, IsNull (v i)) (ht : ∀ i ∈ s, IsFuture (v i)) :
    IsFutureTimelike (hard3 + hard4 + ∑ i ∈ s, v i) := by
  let S := ∑ i ∈ s, v i
  have hS : 0 ≤ normSq S := future_null_sum_normSq_nonneg s v hn ht
  have htime : 0 ≤ S 0 := by
    change 0 ≤ (∑ i ∈ s, v i) 0
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg (fun i hi => le_of_lt (ht i hi))
  constructor
  · change 0 < (hard3 + hard4 + S) 0
    norm_num [hard3, hard4, Pi.add_apply]
    linarith
  · change 0 < normSq (hard3 + hard4 + S)
    have he : normSq (hard3 + hard4 + S) = 4 + 4 * S 0 + normSq S := by
      change (1+1+S 0)*(1+1+S 0) - (1+ -1+S 1)*(1+ -1+S 1) -
        (0+0+S 2)*(0+0+S 2) - (0+0+S 3)*(0+0+S 3) =
        4+4*S 0+(S 0*S 0-S 1*S 1-S 2*S 2-S 3*S 3)
      ring
    rw [he]
    linarith

/-- The one-incoming propagator is nonzero for nonempty outgoing sides with
strictly positive incoming-outgoing pair products. -/
theorem mixed_subset_channel_nonzero {ι : Type*} (s sc : Finset ι) (v : ι → Q4)
    (p q : Q4) (hp : IsNull p) (hq : IsNull q)
    (hpt : IsFuture p) (hqt : IsFuture q)
    (hs : s.Nonempty) (hsc : sc.Nonempty)
    (hps : ∀ i ∈ s, 0 < dot p (v i))
    (hqsc : ∀ i ∈ sc, 0 < dot q (v i))
    (hc : p+q = (∑ i ∈ s, v i) + ∑ i ∈ sc, v i) :
    normSq (p - ∑ i ∈ s, v i) ≠ 0 := by
  apply mixed_channel_nonzero p q _ _ hp hq hpt hqt hc
  · rw [dot_sum_right]
    exact Finset.sum_pos hps hs
  · rw [dot_sum_right]
    exact Finset.sum_pos hqsc hsc

/-- In the future null region, a nonzero pair invariant is strictly positive. -/
theorem null_dot_pos_of_ne_zero (p q : Q4) (hp : IsNull p) (hq : IsNull q)
    (hpt : IsFuture p) (hqt : IsFuture q) (hne : dot p q ≠ 0) :
    0 < dot p q :=
  lt_of_le_of_ne (null_dot_nonneg p q hp hq (le_of_lt hpt) (le_of_lt hqt))
    (Ne.symm hne)

/-- A channel with at least two outgoing legs is nonzero if distinct pair
invariants are nonzero; future nullness supplies their positive signs. -/
theorem outgoing_channel_nonzero {ι : Type*} (s : Finset ι) (v : ι → Q4)
    (hn : ∀ i ∈ s, IsNull (v i)) (ht : ∀ i ∈ s, IsFuture (v i))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (v i) (v j) ≠ 0)
    (hcard : 1 < s.card) : normSq (∑ i ∈ s, v i) ≠ 0 := by
  apply ne_of_gt
  apply sum_normSq_pos
  · intro i hi j hj
    exact null_dot_nonneg (v i) (v j) (hn i hi) (hn j hj)
      (le_of_lt (ht i hi)) (le_of_lt (ht j hj))
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
    exact ⟨i, hi, j, hj, null_dot_pos_of_ne_zero (v i) (v j)
      (hn i hi) (hn j hj) (ht i hi) (ht j hj) (hsep i hi j hj hij)⟩

/-- A channel with both incoming legs is the outgoing complement by conservation. -/
theorem both_incoming_channel_nonzero {ι : Type*} (s sc : Finset ι) (v : ι → Q4)
    (p q : Q4) (hc : p+q = (∑ i ∈ s, v i) + ∑ i ∈ sc, v i)
    (hn : ∀ i ∈ sc, IsNull (v i)) (ht : ∀ i ∈ sc, IsFuture (v i))
    (hsep : ∀ i ∈ sc, ∀ j ∈ sc, i ≠ j → dot (v i) (v j) ≠ 0)
    (hcard : 1 < sc.card) : normSq (p+q - ∑ i ∈ s, v i) ≠ 0 := by
  have he : p+q - (∑ i ∈ s, v i) = ∑ i ∈ sc, v i := by
    rw [hc]
    abel
  rw [he]
  exact outgoing_channel_nonzero sc v hn ht hsep hcard

/-- The mixed channel conclusion with the same nonzero-pair premise as the
outgoing-channel theorem. No sign of a channel invariant is assumed. -/
theorem mixed_subset_channel_nonzero_of_separation {ι : Type*}
    (s sc : Finset ι) (v : ι → Q4) (p q : Q4)
    (hp : IsNull p) (hq : IsNull q) (hpt : IsFuture p) (hqt : IsFuture q)
    (hs : s.Nonempty) (hsc : sc.Nonempty)
    (hns : ∀ i ∈ s, IsNull (v i)) (hns' : ∀ i ∈ sc, IsNull (v i))
    (hts : ∀ i ∈ s, IsFuture (v i)) (hts' : ∀ i ∈ sc, IsFuture (v i))
    (hps : ∀ i ∈ s, dot p (v i) ≠ 0)
    (hqsc : ∀ i ∈ sc, dot q (v i) ≠ 0)
    (hc : p+q = (∑ i ∈ s, v i) + ∑ i ∈ sc, v i) :
    normSq (p - ∑ i ∈ s, v i) ≠ 0 := by
  exact mixed_subset_channel_nonzero s sc v p q hp hq hpt hqt hs hsc
    (fun i hi => null_dot_pos_of_ne_zero p (v i) hp (hns i hi) hpt (hts i hi) (hps i hi))
    (fun i hi => null_dot_pos_of_ne_zero q (v i) hq (hns' i hi) hqt (hts' i hi) (hqsc i hi)) hc

/-- Positive rational energy rescaling preserves future nullness. -/
theorem positive_scale_future_null (e : ℚ) (p : Q4) (he : 0 < e)
    (hn : IsNull p) (ht : IsFuture p) : IsNull (e • p) ∧ IsFuture (e • p) := by
  constructor
  · unfold IsNull
    rw [normSq_smul, hn, mul_zero]
  · change 0 < e * p 0
    exact mul_pos he ht

end PhysicalKinematics

#print axioms PhysicalKinematics.recoil2_null
#print axioms PhysicalKinematics.physical_recoil
#print axioms PhysicalKinematics.direction_null
#print axioms PhysicalKinematics.direction_pair

#print axioms PhysicalKinematics.null_dot_nonneg
#print axioms PhysicalKinematics.mixed_subset_channel_nonzero
#print axioms PhysicalKinematics.sum_normSq_pos

#print axioms PhysicalKinematics.seed_total_future_timelike

#print axioms PhysicalKinematics.outgoing_channel_nonzero
#print axioms PhysicalKinematics.both_incoming_channel_nonzero

#print axioms PhysicalKinematics.mixed_subset_channel_nonzero_of_separation
#print axioms PhysicalKinematics.positive_scale_future_null
