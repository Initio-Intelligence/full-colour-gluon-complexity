import GluonHardness.Kinematics
import GluonHardness.MultiSoftRecoil

/-! Exact rational representatives of the actual multisoft recoil family. -/
noncomputable section
namespace Color.RationalRecoilBridge
open FourGluonSeed
abbrev Q4 := PhysicalKinematics.Q4

def realify (p : Q4) : R4 := fun μ => (p μ : ℝ)

@[simp] theorem realify_add (p q : Q4) : realify (p+q) = realify p+realify q := by
  ext μ
  simp [realify]

@[simp] theorem realify_sub (p q : Q4) : realify (p-q) = realify p-realify q := by
  ext μ
  simp [realify]

@[simp] theorem realify_neg (p : Q4) : realify (-p) = -realify p := by
  ext μ
  simp [realify]

@[simp] theorem realify_smul (a : ℚ) (p : Q4) : realify (a • p) = (a : ℝ) • realify p := by
  ext μ
  simp [realify]

@[simp] theorem realify_dot (p q : Q4) :
    dot (realify p) (realify q) = (PhysicalKinematics.dot p q : ℝ) := by
  simp [dot,PhysicalKinematics.dot,realify]

@[simp] theorem realify_sum {ι : Type*} (s : Finset ι) (p : ι → Q4) :
    realify (∑ i ∈ s, p i) = ∑ i ∈ s, realify (p i) := by
  ext μ
  simp [realify]

@[simp] theorem realify_ell : realify PhysicalKinematics.ell = MultiSoftRecoil.ell := by
  ext μ
  fin_cases μ <;> norm_num [realify,PhysicalKinematics.ell,MultiSoftRecoil.ell]

@[simp] theorem realify_recoil1 (Q : Q4) :
    realify (PhysicalKinematics.recoil1 Q PhysicalKinematics.ell) =
      MultiSoftRecoil.incomingFirst (realify Q) := by
  simp [PhysicalKinematics.recoil1,PhysicalKinematics.normSq,
    MultiSoftRecoil.incomingFirst,← realify_ell]

@[simp] theorem realify_recoil2 (Q : Q4) :
    realify (PhysicalKinematics.recoil2 Q PhysicalKinematics.ell) =
      MultiSoftRecoil.incomingSecond (realify Q) := by
  simp [PhysicalKinematics.recoil2,MultiSoftRecoil.incomingSecond]

def totalOutgoing {m : ℕ} (q : Fin m → Q4) (e : Fin m → ℚ) : Q4 :=
  PhysicalKinematics.hard3+PhysicalKinematics.hard4+∑ i, e i • q i

theorem realify_base :
    realify (PhysicalKinematics.hard3+PhysicalKinematics.hard4) = MultiSoftRecoil.base := by
  ext μ
  fin_cases μ <;> norm_num [realify,PhysicalKinematics.hard3,PhysicalKinematics.hard4,MultiSoftRecoil.base]

theorem realify_totalOutgoing {m : ℕ} (q : Fin m → Q4) (e : Fin m → ℚ) :
    realify (totalOutgoing q e) =
      MultiSoftRecoil.totalOutgoing (fun i => realify (q i)) (fun i => (e i : ℝ)) := by
  simp only [totalOutgoing,realify_add,realify_sum,realify_smul,MultiSoftRecoil.totalOutgoing]
  rw [← realify_add,realify_base]

theorem incoming_future (Q : Q4) (hQ : PhysicalKinematics.IsFutureTimelike Q) :
    0 < MultiSoftRecoil.incomingFirst (realify Q) 0 ∧
      0 < MultiSoftRecoil.incomingSecond (realify Q) 0 := by
  rw [← realify_recoil1,← realify_recoil2]
  have h1 := PhysicalKinematics.recoil1_future Q hQ
  have h2 := PhysicalKinematics.recoil2_future Q hQ
  dsimp [PhysicalKinematics.IsFuture] at h1 h2
  dsimp [realify]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

def seed (i : Fin 4) : Q4 :=
  ![-PhysicalKinematics.ell, -PhysicalKinematics.seedIncoming2,
    PhysicalKinematics.hard3,PhysicalKinematics.hard4] i

theorem realify_seed (i : Fin 4) : realify (seed i) = momentum i := by
  ext μ
  fin_cases i <;> fin_cases μ <;>
    norm_num [realify,seed,PhysicalKinematics.ell,PhysicalKinematics.seedIncoming2,
      PhysicalKinematics.hard3,PhysicalKinematics.hard4,momentum]

def momenta {m : ℕ} (q : Fin m → Q4) (e : Fin m → ℚ) : Fin 4 ⊕ Fin m → Q4
  | .inl a => if a=0 then -PhysicalKinematics.recoil1 (totalOutgoing q e) PhysicalKinematics.ell
      else if a=1 then -PhysicalKinematics.recoil2 (totalOutgoing q e) PhysicalKinematics.ell
      else seed a
  | .inr i => e i • q i

theorem realify_momenta {m : ℕ} (q : Fin m → Q4) (e : Fin m → ℚ) (i : Fin 4 ⊕ Fin m) :
    realify (momenta q e i) =
      MultiSoftRecoil.momenta (fun j => realify (q j)) (fun j => (e j : ℝ)) i := by
  cases i with
  | inl a =>
    simp only [momenta,MultiSoftRecoil.momenta]
    split_ifs <;> simp [realify_totalOutgoing,realify_seed]
  | inr i => simp [momenta,MultiSoftRecoil.momenta]

theorem momenta_rational {m : ℕ} (q : Fin m → Q4) (e : Fin m → ℚ) (i : Fin 4 ⊕ Fin m) :
    ∃ P : Q4, realify P =
      MultiSoftRecoil.momenta (fun j => realify (q j)) (fun j => (e j : ℝ)) i :=
  ⟨momenta q e i,realify_momenta q e i⟩

#print axioms realify_dot
#print axioms realify_recoil1
#print axioms realify_recoil2
#print axioms realify_totalOutgoing
#print axioms incoming_future
#print axioms realify_momenta
#print axioms momenta_rational
end Color.RationalRecoilBridge
