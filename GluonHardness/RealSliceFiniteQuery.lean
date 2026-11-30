import GluonHardness.MultiSoftFiniteKinematics
import GluonHardness.MultiSoftRationalEncoding
import GluonHardness.RealSliceDirectionControl

/-! Actual bounded real-slice nodes give finite admissible rational scattering queries. -/
noncomputable section
namespace Color.RealSliceFiniteQuery
open FourGluonSeed MultiSoftRecoil MultiSoftPolynomial MultiSoftFiniteKinematics
open RealSliceDirectionControl RealSliceChannelUnits RealSlicePhysicalBasis
open MultiSoftRationalEncoding MultiSoftAmplitudePrecision
open SeedAngularCurrent RealSliceCurrent PolynomialCurrentPath
variable {m : ℕ}

structure Admissible (p : Fin (4+m) → R4) (E : Fin (4+m) → Fin 2 → R4) : Prop where
  conservation : (∑ i,p i)=0
  null : ∀ i,dot (p i) (p i)=0
  nonzero : ∀ i,p i≠0
  channels : AllChannelsNonzero p
  basis : TreeInclusiveBasis.PhysicalBasis p E
  incoming : ∀ i,p i 0<0 ↔ i=0 ∨ i=1
  energy_nonzero : ∀ i,p i 0≠0

theorem Admissible.outgoing_positive {p : Fin (4+m) → R4} {E : Fin (4+m) → Fin 2 → R4}
    (h : Admissible p E) (i : Fin (4+m)) (hi : i≠0) (hi' : i≠1) : 0<p i 0 := by
  have hn : ¬p i 0<0 := by rw [h.incoming]; simp [hi,hi']
  exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (h.energy_nonzero i))

def queryMomenta (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (j s k m : ℕ) : Fin (4+m) → R4 :=
  fullMomenta (softDirections parentZ parentW j s m) (diagonalEnergy ((1/2 : ℝ)^k))

def queryBasis (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j) (j s k m : ℕ) : Fin (4+m) → Fin 2 → R4 :=
  fullPolarizations (softDirections parentZ parentW j s m) (softBasis parentZ parentW j s m)
    (diagonalEnergy ((1/2 : ℝ)^k))

theorem query_admissible (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (m j J s B L k : ℕ) (hj : j≤J) (hs : s≤B)
    (hl : Legal (Zpath hardZ hardW parentZ parentW j) (Wpath hardZ hardW parentZ parentW j) m s)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    Admissible (queryMomenta parentZ parentW j s k m) (queryBasis parentZ parentW j s k m) := by
  have hb := actual_direction_bound parentZ parentW m j J s B hj hs
  have hi := actual_quarter_integral parentZ parentW m j J s B hj hs
  have hq := separation parentZ parentW j s m hl
  have hp := dyadic_kinematics (softDirections parentZ parentW j s m) (softBasis parentZ parentW j s m)
    hq (directionGuard m J B) 0 L k hb hi (softBasis_transverse parentZ parentW j s m)
    (softBasis_orthonormal parentZ parentW j s m) hk
  have hsign := fullMomenta_signs (softDirections parentZ parentW j s m) (directionGuard m J B) 0 L k
    hb (fun i => RealSlicePhysicalBasis.energy_pos _) hk
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.2,hsign.1,hsign.2⟩

theorem query_internal_regular (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (m j J s B L k : ℕ) (hj : j≤J) (hs : s≤B)
    (hl : Legal (Zpath hardZ hardW parentZ parentW j) (Wpath hardZ hardW parentZ parentW j) m s)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) (root : Fin (4+m)) :
    TreeWardTheorem.InternalChannelsRegular (queryMomenta parentZ parentW j s k m) (Finset.univ.erase root) :=
  (query_admissible parentZ parentW m j J s B L k hj hs hl hk).channels.internal root

theorem query_rational (parentZ parentW : ∀ j : ℕ, Fin 4 ⊕ Fin j)
    (m j J s B L k : ℕ) (hj : j≤J) (hs : s≤B)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    ∃ (d : ℤ) (z : Fin (4+m) → Fin 4 → ℤ),
      0<d ∧ d≤(2 : ℤ)^encodingHeight m k (directionGuard m J B) ∧
      (∀ i μ, |z i μ|≤(2 : ℤ)^encodingHeight m k (directionGuard m J B)) ∧
      (∀ i,RationalRecoilBridge.realify (fun μ => (z i μ : ℚ)/(d : ℚ))=
        queryMomenta parentZ parentW j s k m i) :=
  fullMomenta_rational _ (directionGuard m J B) 0 L k
    (actual_direction_bound parentZ parentW m j J s B hj hs)
    (actual_quarter_integral parentZ parentW m j J s B hj hs) hk

#print axioms query_admissible
#print axioms query_internal_regular
#print axioms query_rational
end Color.RealSliceFiniteQuery
