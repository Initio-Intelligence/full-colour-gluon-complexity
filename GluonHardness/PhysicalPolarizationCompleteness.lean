import GluonHardness.TreeGaugeShift
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! Completeness of any real orthonormal transverse pair, modulo the null gauge direction. -/
noncomputable section
namespace Color.PhysicalPolarizationCompleteness
open FourGluonSeed TreeAmplitudeModel
open scoped BigOperators

def spatial (X : R4) : Fin 3 → ℝ := fun a => X a.succ

def spatialPair (X Y : Fin 3 → ℝ) : ℝ := ∑ a, X a * Y a

def timeVector : R4 := ![1,0,0,0]

def temporalGauge (p X : R4) : R4 := X - (X 0 / p 0) • p

theorem dot_spatial (X Y : R4) : dot X Y = X 0*Y 0-spatialPair (spatial X) (spatial Y) := by
  simp [dot,spatialPair,spatial,Fin.sum_univ_succ]
  ring

theorem spatialPair_comm (X Y : Fin 3 → ℝ) : spatialPair X Y = spatialPair Y X := by
  unfold spatialPair
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem null_time_ne_zero (p : R4) (hp : dot p p = 0) (hne : p ≠ 0) : p 0 ≠ 0 := by
  intro h0
  have h := hp
  simp only [dot,h0,zero_mul,zero_sub] at h
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  have h3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  apply hne
  funext a
  fin_cases a <;> simp [h0,h1,h2,h3]

theorem temporalGauge_eq_reference (p X : R4) :
    temporalGauge p X = TreeSoftRecoil.referenceGauge p timeVector X := by
  simp [temporalGauge,TreeSoftRecoil.referenceGauge,timeVector,dot]

theorem temporalGauge_zero (p X : R4) (hp0 : p 0 ≠ 0) : temporalGauge p X 0 = 0 := by
  simp [temporalGauge,div_mul_cancel₀ _ hp0]

theorem temporalGauge_transverse (p X : R4) (hp : dot p p = 0)
    (hX : dot p X = 0) (hp0 : p 0 ≠ 0) : dot p (temporalGauge p X) = 0 := by
  rw [temporalGauge_eq_reference]
  exact (TreeSoftRecoil.referenceGauge_transverse p timeVector X hp hX (by simpa [timeVector,dot] using hp0)).1

theorem temporalGauge_pairing (p X Y : R4) (hp : dot p p = 0)
    (hX : dot p X = 0) (hY : dot p Y = 0) :
    dot (temporalGauge p X) (temporalGauge p Y) = dot X Y := by
  rw [temporalGauge_eq_reference,temporalGauge_eq_reference]
  exact TreeSoftRecoil.referenceGauge_pairing p timeVector X Y hp hX hY

theorem spatialGauge_pairing (p X Y : R4) (hp : dot p p = 0)
    (hX : dot p X = 0) (hY : dot p Y = 0) (hp0 : p 0 ≠ 0) :
    spatialPair (spatial (temporalGauge p X)) (spatial (temporalGauge p Y)) = -dot X Y := by
  have h := temporalGauge_pairing p X Y hp hX hY
  rw [dot_spatial,temporalGauge_zero p X hp0,zero_mul,zero_sub] at h
  linarith

def normal (p : R4) : Fin 3 → ℝ := fun a => spatial p a / p 0

theorem normal_norm (p : R4) (hp : dot p p = 0) (hp0 : p 0 ≠ 0) :
    spatialPair (normal p) (normal p) = 1 := by
  simp [spatialPair,normal,spatial,Fin.sum_univ_succ]
  field_simp
  simp only [dot] at hp
  nlinarith

theorem normal_spatialGauge (p X : R4) (hp : dot p p = 0)
    (hX : dot p X = 0) (hp0 : p 0 ≠ 0) :
    spatialPair (normal p) (spatial (temporalGauge p X)) = 0 := by
  have h := temporalGauge_transverse p X hp hX hp0
  rw [dot_spatial,temporalGauge_zero p X hp0,mul_zero,zero_sub,neg_eq_zero] at h
  unfold spatialPair normal
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  change spatialPair (spatial p) (spatial (temporalGauge p X)) / p 0 = 0
  rw [h]
  simp

/-- A complete Euclidean frame obtained by temporal gauge-fixing the two vectors. -/
def frame (p : R4) (e : Fin 2 → R4) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![spatial (temporalGauge p (e 0)),spatial (temporalGauge p (e 1)),normal p]

theorem frame_orthogonal (p : R4) (e : Fin 2 → R4) (hp : dot p p = 0)
    (hp0 : p 0 ≠ 0) (he : ∀ a, dot p (e a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0)) :
    frame p e * (frame p e).transpose = 1 := by
  have h00 := spatialGauge_pairing p (e 0) (e 0) hp (he 0) (he 0) hp0
  have h01 := spatialGauge_pairing p (e 0) (e 1) hp (he 0) (he 1) hp0
  have h10 := spatialGauge_pairing p (e 1) (e 0) hp (he 1) (he 0) hp0
  have h11 := spatialGauge_pairing p (e 1) (e 1) hp (he 1) (he 1) hp0
  have hn0 := normal_spatialGauge p (e 0) hp (he 0) hp0
  have hn1 := normal_spatialGauge p (e 1) hp (he 1) hp0
  have h0n := (spatialPair_comm _ _).trans hn0
  have h1n := (spatialPair_comm _ _).trans hn1
  have hnn := normal_norm p hp hp0
  simp [hoe] at h00 h01 h10 h11
  ext a b
  change spatialPair (frame p e a) (frame p e b) = if a=b then 1 else 0
  fin_cases a <;> fin_cases b <;>
    simp [frame,h00,h01,h10,h11,hn0,hn1,h0n,h1n,hnn]

theorem temporalGauge_expansion (p : R4) (e : Fin 2 → R4) (J : R4)
    (hp : dot p p = 0) (hp0 : p 0 ≠ 0) (he : ∀ a, dot p (e a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0)) (hJ : dot p J = 0) :
    temporalGauge p J = (-dot J (e 0)) • temporalGauge p (e 0) +
      (-dot J (e 1)) • temporalGauge p (e 1) := by
  have hrow := frame_orthogonal p e hp hp0 he hoe
  have hcol : (frame p e).transpose * frame p e = 1 := mul_eq_one_comm.mp hrow
  have h0 := spatialGauge_pairing p (e 0) J hp (he 0) hJ hp0
  have h1 := spatialGauge_pairing p (e 1) J hp (he 1) hJ hp0
  have hn := normal_spatialGauge p J hp hJ hp0
  rw [dot_comm (e 0) J] at h0
  rw [dot_comm (e 1) J] at h1
  have hcoeff : (frame p e).mulVec (spatial (temporalGauge p J)) =
      ![-dot J (e 0),-dot J (e 1),0] := by
    ext a
    change spatialPair (frame p e a) (spatial (temporalGauge p J)) = _
    fin_cases a <;> simp [frame,h0,h1,hn]
  have hm : (frame p e).transpose.mulVec ((frame p e).mulVec (spatial (temporalGauge p J))) =
      spatial (temporalGauge p J) := by
    rw [Matrix.mulVec_mulVec,hcol,Matrix.one_mulVec]
  rw [hcoeff] at hm
  have hs : spatial (temporalGauge p J) =
      (-dot J (e 0)) • spatial (temporalGauge p (e 0)) +
      (-dot J (e 1)) • spatial (temporalGauge p (e 1)) := by
    rw [← hm]
    ext a
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.transpose,frame]
    ring
  ext a
  fin_cases a
  · simp [temporalGauge_zero p _ hp0]
  · simpa [spatial] using congrFun hs (0 : Fin 3)
  · simpa [spatial] using congrFun hs (1 : Fin 3)
  · simpa [spatial] using congrFun hs (2 : Fin 3)

/-- Any transverse vector lies in the span of the pair modulo the gauge direction. -/
theorem transverse_decomposition (p : R4) (e : Fin 2 → R4) (J : R4)
    (hp : dot p p = 0) (hne : p ≠ 0) (he : ∀ a, dot p (e a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0)) (hJ : dot p J = 0) :
    ∃ r : ℝ, J = (-dot J (e 0)) • e 0 + (-dot J (e 1)) • e 1 + r • p := by
  have hg := temporalGauge_expansion p e J hp (null_time_ne_zero p hp hne) he hoe hJ
  refine ⟨J 0 / p 0 + dot J (e 0) * (e 0 0 / p 0) + dot J (e 1) * (e 1 0 / p 0),?_⟩
  ext a
  have h := congrFun hg a
  simp only [temporalGauge,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
  linear_combination h

/-- Complete physical polarization contraction on the transverse quotient. -/
theorem transverse_completeness (p : R4) (e : Fin 2 → R4) (J K : R4)
    (hp : dot p p = 0) (hne : p ≠ 0) (he : ∀ a, dot p (e a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0))
    (hJ : dot p J = 0) (hK : dot p K = 0) :
    (∑ a : Fin 2, dot J (e a) * dot K (e a)) = -dot J K := by
  obtain ⟨r,hr⟩ := transverse_decomposition p e J hp hne he hoe hJ
  have hd := congrArg (fun X => dot X K) hr
  simp only [TreeSoftRecoil.dot_add_left,TreeSoftRecoil.dot_smul_left,hK,mul_zero,add_zero] at hd
  rw [dot_comm (e 0) K,dot_comm (e 1) K] at hd
  simp [Fin.sum_univ_succ]
  linear_combination hd

/-- The temporal transverse projector, evaluated on two conserved real currents. -/
def temporalProjector (p J K : R4) : ℝ :=
  spatialPair (spatial J) (spatial K) -
    spatialPair (spatial J) (spatial p) * spatialPair (spatial K) (spatial p) / (p 0)^2

theorem temporalProjector_transverse (p J K : R4) (hp0 : p 0 ≠ 0)
    (hJ : dot p J = 0) (hK : dot p K = 0) : temporalProjector p J K = -dot J K := by
  rw [dot_comm p J,dot_spatial] at hJ
  rw [dot_comm p K,dot_spatial] at hK
  have hj : spatialPair (spatial J) (spatial p) = J 0*p 0 := by linarith
  have hk : spatialPair (spatial K) (spatial p) = K 0*p 0 := by linarith
  rw [temporalProjector,hj,hk,dot_spatial]
  field_simp
  ring

theorem physical_projector_contraction (p : R4) (e : Fin 2 → R4) (J K : R4)
    (hp : dot p p = 0) (hne : p ≠ 0) (he : ∀ a, dot p (e a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0))
    (hJ : dot p J = 0) (hK : dot p K = 0) :
    (∑ a : Fin 2, dot J (e a) * dot K (e a)) = temporalProjector p J K := by
  rw [transverse_completeness p e J K hp hne he hoe hJ hK,
    temporalProjector_transverse p J K (null_time_ne_zero p hp hne) hJ hK]

open TreeGaugeShift TreeRootIndependence TreeWardTheorem TreeWardInduction TreePartitions

theorem root_current_transverse {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (hroot : root ∈ S)
    (hcons : (∑ k ∈ S, p k) = 0) (hp : ∀ k ∈ S, dot (p k) (p k) = 0)
    (hε : ∀ k ∈ S, k ≠ root → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (S.erase root)) :
    dot (p root) (amputatedCurrent p ε c (S.erase root) (c root)) = 0 := by
  have hw := (currents_transverse p ε c (S.erase root)
    (fun k hk => hp k (Finset.mem_of_mem_erase hk))
    (fun k hk => hε k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)) hP).1 (c root)
  have hs : subsetMomentum p (S.erase root) = -p root := by
    have hh := Finset.sum_erase_add (s := S) p hroot
    rw [hcons] at hh
    exact eq_neg_of_add_eq_zero_left hh
  rw [hs] at hw
  simp only [dot,Pi.neg_apply] at hw ⊢
  linear_combination -hw

theorem supported_root_eval {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (B : R4) :
    supportedAmplitude p (Function.update ε root B) c S root =
      -(Complex.I^(S.card-3)) * (dot B (amputatedCurrent p ε c (S.erase root) (c root)) : ℂ) := by
  simp only [supportedAmplitude,Function.update_self,
    amputatedCurrent_update_outside p ε c (S.erase root) root (Finset.notMem_erase _ _)]

theorem complex_basis_contraction (z : ℂ) (e : Fin 2 → R4) (J K : R4) :
    (∑ a : Fin 2, (z*(dot (e a) J : ℂ))*star (z*(dot (e a) K : ℂ))) =
      z*star z*((∑ a : Fin 2, dot J (e a)*dot K (e a) : ℝ) : ℂ) := by
  simp [Fin.sum_univ_succ,star_mul',dot_comm J,dot_comm K]
  ring

theorem phase_norm (m : ℕ) : -(Complex.I^m)*star (-(Complex.I^m)) = 1 := by
  simp only [star_neg,star_pow,Complex.star_def,Complex.conj_I,neg_mul_neg]
  rw [← mul_pow]
  simp

/-- The two-basis physical density equals the temporal-projector contraction of
the actual Ward-transverse root currents, with the original amplitude phase. -/
theorem supported_root_density_projector {n : ℕ} (p ε : Fin n → R4)
    (c d : Fin n → ColorIndex) (S : Finset (Fin n)) (root : Fin n)
    (hroot : root ∈ S) (hcons : (∑ k ∈ S, p k) = 0)
    (hp : ∀ k ∈ S, dot (p k) (p k) = 0) (hne : p root ≠ 0)
    (hε : ∀ k ∈ S, k ≠ root → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (S.erase root)) (e : Fin 2 → R4)
    (he : ∀ a, dot (p root) (e a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0)) :
    (∑ a : Fin 2, supportedAmplitude p (Function.update ε root (e a)) c S root *
      star (supportedAmplitude p (Function.update ε root (e a)) d S root)) =
      (temporalProjector (p root) (amputatedCurrent p ε c (S.erase root) (c root))
        (amputatedCurrent p ε d (S.erase root) (d root)) : ℂ) := by
  simp only [supported_root_eval]
  rw [complex_basis_contraction,phase_norm,one_mul]
  congr 1
  exact physical_projector_contraction (p root) e _ _ (hp root hroot) hne he hoe
    (root_current_transverse p ε c S root hroot hcons hp hε hP)
    (root_current_transverse p ε d S root hroot hcons hp hε hP)

theorem supported_leg_basis_independent {n : ℕ} (p ε : Fin n → R4)
    (c d : Fin n → ColorIndex) (S : Finset (Fin n)) (root i : Fin n)
    (hroot : root ∈ S) (hi : i ∈ S) (hcons : (∑ k ∈ S, p k) = 0)
    (hp : ∀ k ∈ S, dot (p k) (p k) = 0) (hne : p i ≠ 0)
    (hε : ∀ k ∈ S, k ≠ i → dot (p k) (ε k) = 0)
    (hP : InternalChannelsRegular p (S.erase i)) (e f : Fin 2 → R4)
    (he : ∀ a, dot (p i) (e a) = 0) (hf : ∀ a, dot (p i) (f a) = 0)
    (hoe : ∀ a b, dot (e a) (e b) = -(if a=b then 1 else 0))
    (hof : ∀ a b, dot (f a) (f b) = -(if a=b then 1 else 0)) :
    (∑ a : Fin 2, supportedAmplitude p (Function.update ε i (e a)) c S root *
      star (supportedAmplitude p (Function.update ε i (e a)) d S root)) =
    (∑ a : Fin 2, supportedAmplitude p (Function.update ε i (f a)) c S root *
      star (supportedAmplitude p (Function.update ε i (f a)) d S root)) := by
  have hr (B : R4) (c' : Fin n → ColorIndex) :=
    supported_amplitude_root_independent p (Function.update ε i B) c' S root i hroot hi hcons
  simp_rw [hr]
  rw [supported_root_density_projector p ε c d S i hi hcons hp hne hε hP e he hoe,
    supported_root_density_projector p ε c d S i hi hcons hp hne hε hP f hf hof]

/-- Circular (positive/negative helicity) components of a complex-linear amplitude. -/
def helicity (A : Fin 2 → ℂ) (a : Fin 2) : ℂ :=
  if a=0 then (A 0+Complex.I*A 1)/(Real.sqrt 2 : ℂ)
  else (A 0-Complex.I*A 1)/(Real.sqrt 2 : ℂ)

/-- The exact unitary two-state change of basis, also for off-diagonal color density. -/
theorem helicity_sum (A B : Fin 2 → ℂ) :
    (∑ a : Fin 2, helicity A a * star (helicity B a)) = ∑ a : Fin 2, A a*star (B a) := by
  have hr : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr' : ((Real.sqrt (2 : ℝ) : ℂ))^2 = 2 := by exact_mod_cast hr
  have hn : (Real.sqrt (2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  simp [Fin.sum_univ_succ,helicity,Complex.conj_I]
  field_simp
  simp only [hr']
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Explicit complex four-vector for the circular polarization basis. -/
def helicityVector (e : Fin 2 → R4) (a : Fin 2) : Fin 4 → ℂ :=
  fun μ => helicity (fun b => (e b μ : ℂ)) a

/-- The complex-linear extension of the original amputated root contraction. -/
def complexifiedRootAmplitude {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (B : Fin 4 → ℂ) : ℂ :=
  let J := amputatedCurrent p ε c (S.erase root) (c root);
  -(Complex.I^(S.card-3)) *
    (B 0*(J 0 : ℂ)-B 1*(J 1 : ℂ)-B 2*(J 2 : ℂ)-B 3*(J 3 : ℂ))

theorem complexifiedRootAmplitude_real {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) (root : Fin n) (B : R4) :
    complexifiedRootAmplitude p ε c S root (fun μ => (B μ : ℂ)) =
      supportedAmplitude p (Function.update ε root B) c S root := by
  rw [supported_root_eval]
  simp [complexifiedRootAmplitude,dot]

theorem complexifiedRootAmplitude_helicity {n : ℕ} (p ε : Fin n → R4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (root : Fin n) (e : Fin 2 → R4) (a : Fin 2) :
    complexifiedRootAmplitude p ε c S root (helicityVector e a) =
      helicity (fun b => supportedAmplitude p (Function.update ε root (e b)) c S root) a := by
  fin_cases a <;>
    simp [complexifiedRootAmplitude,helicityVector,helicity,supported_root_eval,dot] <;> ring

theorem supported_helicity_sum {n : ℕ} (p ε : Fin n → R4)
    (c d : Fin n → ColorIndex) (S : Finset (Fin n)) (root : Fin n) (e : Fin 2 → R4) :
    (∑ a : Fin 2, complexifiedRootAmplitude p ε c S root (helicityVector e a) *
      star (complexifiedRootAmplitude p ε d S root (helicityVector e a))) =
    (∑ a : Fin 2, supportedAmplitude p (Function.update ε root (e a)) c S root *
      star (supportedAmplitude p (Function.update ε root (e a)) d S root)) := by
  simp only [complexifiedRootAmplitude_helicity]
  exact helicity_sum _ _

#print axioms null_time_ne_zero
#print axioms frame_orthogonal
#print axioms transverse_decomposition
#print axioms transverse_completeness
#print axioms physical_projector_contraction
#print axioms supported_root_density_projector
#print axioms supported_leg_basis_independent
#print axioms helicity_sum
#print axioms supported_helicity_sum
end Color.PhysicalPolarizationCompleteness
