import GluonHardness.MultiSoftOrderedLimit
import GluonHardness.TreeInclusiveObservable

/-! Complete finite external-color and two-polarization sum for the actual ordered limit. -/
noncomputable section
namespace Color.MultiSoftInclusiveLimit
open FourGluonSeed TreeAmplitudeModel MultiSoftRecoil MultiSoftPrefixes
open MultiSoftPrefixBoundary MultiSoftPrefixNormalization MultiSoftOrderedCurrent MultiSoftOrderedLimit
open JointSoftRegularization Filter Topology
variable {m : ℕ}

def orderedSquaredNorm (q : Fin m → R4) (E : Fin m → Fin 2 → R4) : ℝ :=
  ∑ a : Fin (4+m) → Fin 2, ∑ c : Fin (4+m) → ColorIndex,
    Complex.normSq (orderedValue q E a m (le_refl m) c)

theorem prefix_full_amplitude (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) (v : Parameter m) :
    prefixAmplitude q E a c m v=
      amplitude (fullMomenta q (ratioEnergy v)) (fun i => fullPolarizations q E (ratioEnergy v) i (a i)) c 0 := by
  have he : embed (m:=m) m v=v := by funext i; simp only [embed,i.isLt,dif_pos]
  have hs : support m m=Finset.univ := by ext i; simp [support]
  simp only [prefixAmplitude,MultiSoftPrefixes.momenta,MultiSoftPrefixes.polarizations,he,hs,
    TreeRootIndependence.supportedAmplitude,TreeJointChannelBridge.actualMomenta,
    Finset.card_univ,Fintype.card_fin,amplitude]

theorem normalized_squaredNorm_eq (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (v : Parameter m) :
    (energyProduct v)^2 * TreeInclusiveObservable.squaredNorm
      (fullMomenta q (ratioEnergy v)) (fullPolarizations q E (ratioEnergy v)) 0 =
    ∑ a : Fin (4+m) → Fin 2, ∑ c : Fin (4+m) → ColorIndex,
      Complex.normSq (normalizedAmplitude q E a c m v) := by
  simp only [TreeInclusiveObservable.squaredNorm,normalizedAmplitude,prefix_full_amplitude,
    Complex.normSq_mul,Complex.normSq_ofReal,Finset.mul_sum,pow_two]

theorem inclusive_joint_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (hE : ∀ i b, dot (q i) (E i b)=0) :
    Tendsto (fun v : Parameter m => (energyProduct v)^2 * TreeInclusiveObservable.squaredNorm
      (fullMomenta q (ratioEnergy v)) (fullPolarizations q E (ratioEnergy v)) 0)
      (punctured m) (𝓝 (orderedSquaredNorm q E)) := by
  have hh : Tendsto (fun v : Parameter m =>
      ∑ a : Fin (4+m) → Fin 2, ∑ c : Fin (4+m) → ColorIndex,
        Complex.normSq (normalizedAmplitude q E a c m v))
      (punctured m) (𝓝 (orderedSquaredNorm q E)) := by
    apply tendsto_finsetSum
    intro a _
    apply tendsto_finsetSum
    intro c _
    exact Complex.continuous_normSq.continuousAt.tendsto.comp
      (ordered_joint_limit q E a hq hE m (le_refl m) c)
  exact hh.congr' (Filter.Eventually.of_forall (fun v => (normalized_squaredNorm_eq q E v).symm))

theorem inclusive_diagonal_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (hE : ∀ i b, dot (q i) (E i b)=0) :
    Tendsto (fun u : ℝ => (energyProduct (diagonal m u))^2 * TreeInclusiveObservable.squaredNorm
      (fullMomenta q (ratioEnergy (diagonal m u)))
      (fullPolarizations q E (ratioEnergy (diagonal m u))) 0)
      (𝓝[≠] 0) (𝓝 (orderedSquaredNorm q E)) :=
  (inclusive_joint_limit q E hq hE).comp (diagonal_tendsto m)

theorem diagonal_energy_square (n : ℕ) (u : ℝ) :
    (energyProduct (diagonal n u))^2=u^(n*(n+1)) := by
  induction n with
  | zero => simp [energyProduct]
  | succ n ih =>
    have hd : diagonal (n+1) u=Fin.snoc (diagonal n u) u := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [diagonal]
    rw [hd,energyProduct_snoc,mul_pow,ih]
    have hp : (∏ i : Fin n,diagonal n u i)=u^n := by simp [diagonal]
    rw [hp,←pow_succ,←pow_mul,←pow_add]
    congr 1
    ring

theorem inclusive_diagonal_power_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (hq : MultiSoftChannelUnits.DirectionSeparation q) (hE : ∀ i b, dot (q i) (E i b)=0) :
    Tendsto (fun u : ℝ => u^(m*(m+1)) * TreeInclusiveObservable.squaredNorm
      (fullMomenta q (ratioEnergy (diagonal m u)))
      (fullPolarizations q E (ratioEnergy (diagonal m u))) 0)
      (𝓝[≠] 0) (𝓝 (orderedSquaredNorm q E)) := by
  simpa only [diagonal_energy_square] using inclusive_diagonal_limit q E hq hE

#print axioms prefix_full_amplitude
#print axioms normalized_squaredNorm_eq
#print axioms inclusive_joint_limit
#print axioms inclusive_diagonal_limit
#print axioms inclusive_diagonal_power_limit
end Color.MultiSoftInclusiveLimit
