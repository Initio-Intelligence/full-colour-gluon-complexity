import GluonHardness.MultiSoftOrderedCurrent
import GluonHardness.MultiSoftPrefixSeed
import GluonHardness.MultiSoftPrefixJoint

/-! Constructive ordered soft-current values starting from the actual four-gluon seed. -/
noncomputable section
namespace Color.MultiSoftOrderedLimit
open FourGluonSeed MultiSoftPrefixes MultiSoftPrefixBoundary MultiSoftPrefixSeed
open MultiSoftPrefixNormalization MultiSoftOrderedCurrent JointSoftRegularization Filter Topology
variable {m : ℕ}

def orderedValue (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) : (k : ℕ) → k≤m → (Fin (4+m) → ColorIndex) → ℂ
  | 0, _, c => feynmanAmplitude (fun i : Fin 4 => polarization i (a (Fin.castAdd m i))) (c ∘ Fin.castAdd m)
  | k+1, hk, c => -currentAction q E a (show k<m by omega)
      (orderedValue q E a k (show k≤m by omega)) c

theorem orderedValue_zero (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) :
    orderedValue q E a 0 (Nat.zero_le m) c=prefixAmplitude q E a c 0 (0 : Fin 0 → ℝ) := by
  exact (prefix_seed_amplitude q E a c).symm

theorem orderedValue_succ (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (k : ℕ) (hk : k+1≤m) (c : Fin (4+m) → ColorIndex) :
    orderedValue q E a (k+1) hk c=
      -currentAction q E a (show k<m by omega) (orderedValue q E a k (show k≤m by omega)) c := rfl

theorem zero_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) :
    Tendsto (normalizedAmplitude q E a c 0) (punctured 0)
      (𝓝 (orderedValue q E a 0 (Nat.zero_le m) c)) := by
  apply tendsto_const_nhds.congr'
  exact Filter.Eventually.of_forall (fun v => by
    have hv : v=(0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    subst v
    rw [normalizedAmplitude,energyProduct_zero,Complex.ofReal_one,one_mul,orderedValue_zero])

/-- The existence inputs are discharged by actual active-prefix regularization in the final wrapper. -/
theorem ordered_limit_of_exists (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (hE : ∀ i b, dot (q i) (E i b)=0)
    (hExists : ∀ k, k≤m → ∀ c : Fin (4+m) → ColorIndex,
      ∃ L : ℂ, Tendsto (normalizedAmplitude q E a c k) (punctured k) (𝓝 L)) :
    ∀ k (hk : k≤m) (c : Fin (4+m) → ColorIndex),
      Tendsto (normalizedAmplitude q E a c k) (punctured k) (𝓝 (orderedValue q E a k hk c)) := by
  intro k
  induction k with
  | zero => intro hk c; exact zero_limit q E a c
  | succ k ih =>
    intro hk c
    obtain ⟨L,hL⟩ := hExists (k+1) hk c
    have he := identify_next_limit q E a c (show k<m by omega) hq hE
      (orderedValue q E a k (show k≤m by omega)) (ih (show k≤m by omega)) L hL
    rw [orderedValue_succ,←he]
    exact hL

/-- The actual joint normalized amplitude equals the recursively constructed ordered current.
No limit-existence or factorization hypothesis remains. -/
theorem ordered_joint_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (hE : ∀ i b, dot (q i) (E i b)=0) (k : ℕ) (hk : k≤m) (c : Fin (4+m) → ColorIndex) :
    Tendsto (normalizedAmplitude q E a c k) (punctured k) (𝓝 (orderedValue q E a k hk c)) := by
  apply ordered_limit_of_exists q E a hq hE _ k hk c
  intro j hj d
  exact MultiSoftPrefixJoint.prefix_amplitude_joint_limit q E a d hq hj

theorem ordered_diagonal_limit (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (hq : MultiSoftChannelUnits.DirectionSeparation q)
    (hE : ∀ i b, dot (q i) (E i b)=0) (k : ℕ) (hk : k≤m) (c : Fin (4+m) → ColorIndex) :
    Tendsto (fun u : ℝ => normalizedAmplitude q E a c k (diagonal k u))
      (𝓝[≠] 0) (𝓝 (orderedValue q E a k hk c)) :=
  (ordered_joint_limit q E a hq hE k hk c).comp (diagonal_tendsto k)

#print axioms orderedValue_zero
#print axioms ordered_limit_of_exists
#print axioms ordered_joint_limit
#print axioms ordered_diagonal_limit
end Color.MultiSoftOrderedLimit
