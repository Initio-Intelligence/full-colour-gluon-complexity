import GluonHardness.EncodedPhysicalQuery
import GluonHardness.EncodedSeedCoordinates
import GluonHardness.SharedPhysicalQuerySemantics
import GluonHardness.RealSliceFiniteQuery

/-! The executable finite-parent query is the literal admissible real-slice query. -/
noncomputable section
namespace Color.EncodedPhysicalQuerySemantics
open EncodedPhysicalQuery EncodedParentCoordinates EncodedParentHierarchy EncodedSeedCoordinates
open SharedPhysicalQuery SharedPhysicalQuerySemantics FourGluonSeed MultiSoftRecoil
open RealSliceChannelUnits RealSliceGeneric RealDirectionGeneric SeedAngularCurrent
open MultiSoftAmplitudePrecision RealSliceDirectionControl RealSliceFiniteQuery

 def numerators (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k) (m j s : Nat) : Fin m → Vec4 :=
  fun i => directionNumerator (sliceCoordinate (parentList parentZ m) (parentList parentW m)
    (4+i.val) (j : Int) (s : Int))

 def input (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k) (m j s k p : Nat) : EncodedPhysicalQuery.Input :=
  (((parentList parentZ m,parentList parentW m),(m,((j : Int),(s : Int)))),(k,p))

 theorem directions_correct (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k) (m j s : Nat) :
    directions (numerators parentZ parentW m j s)=softDirections parentZ parentW j s m := by
  funext i
  let z := coordinates parentZ parentW (j : ℂ) (s : ℂ) m (softLabel m i)
  let v := sliceCoordinate (parentList parentZ m) (parentList parentW m) (4+i.val) (j : Int) (s : Int)
  have hh : realize v=2*z := by
    simpa [v,z,coordinates,softLabel,PolynomialCurrentPath.earlierLabel,label_emitted] using
      slice_path parentZ parentW m (4+i.val) (by omega) (j : Int) (s : Int)
  have hr := congrArg Complex.re hh
  have hi := congrArg Complex.im hh
  norm_num [realize,Complex.mul_re,Complex.mul_im] at hr hi
  have ha : z.re=(v.1 : ℝ)/2 := by linarith
  have hb : z.im=(v.2 : ℝ)/2 := by linarith
  change (4 : ℝ)⁻¹ • realVec (directionNumerator v)=realDirection z
  rw [realDirection,ha,hb]
  funext μ
  fin_cases μ <;> simp [directionNumerator,realVec,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

 theorem compile_eq (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k) (m j s k p : Nat) :
    EncodedPhysicalQuery.compile (input parentZ parentW m j s k p)=
      SharedPhysicalQuery.compile ((k,List.ofFn (numerators parentZ parentW m j s)),p) := by
  simp only [EncodedPhysicalQuery.compile,input,directionList_ofFn]
  rfl

 theorem query_recoil_nonzero (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k)
    (m j J s B L k : Nat) (hj : j≤J) (hs : s≤B)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    dot (totalOutgoing (softDirections parentZ parentW j s m)
      (MultiSoftPolynomial.diagonalEnergy ((1/2 : ℝ)^k))) ell≠0 := by
  have hb := actual_direction_bound parentZ parentW m j J s B hj hs
  have hr := radius_bounds m (directionGuard m J B) 0 L k hk
  have ht : |(1/2 : ℝ)^k|≤1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact ne_of_gt (lt_of_lt_of_le (by norm_num)
    (MultiSoftFiniteKinematics.recoil_positive _ _ _ hb ht hr.1))

 theorem compile_decode_query (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k)
    (m j J s B L k p : Nat) (hj : j≤J) (hs : s≤B)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    decode (EncodedPhysicalQuery.compile (input parentZ parentW m j s k p)).1=
      List.ofFn (queryMomenta parentZ parentW j s k m) := by
  rw [compile_eq]
  have hR := query_recoil_nonzero parentZ parentW m j J s B L k hj hs hk
  rw [← directions_correct parentZ parentW m j s] at hR
  rw [compile_decode _ _ _ hR,directions_correct]
  rfl

 theorem compile_denominator_positive (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k)
    (m j J s B L k p : Nat) (hj : j≤J) (hs : s≤B)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    0 < (EncodedPhysicalQuery.compile (input parentZ parentW m j s k p)).1.1 := by
  rw [compile_eq]
  apply compile_denominator_pos
  rw [directions_correct]
  exact query_recoil_nonzero parentZ parentW m j J s B L k hj hs hk

/-- Total interpretation of the serialized momentum list. The compiler length
    theorem and exact output equality ensure every physical leg is present. -/
def decodedMomenta (data : Query) (m : Nat) : Fin (4+m) → R4 :=
  fun i => (decode data.1)[i.val]?.getD 0

theorem compiledMomenta_eq (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k)
    (m j J s B L k p : Nat) (hj : j≤J) (hs : s≤B)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    decodedMomenta (EncodedPhysicalQuery.compile (input parentZ parentW m j s k p)) m=
      queryMomenta parentZ parentW j s k m := by
  funext i
  simp only [decodedMomenta,compile_decode_query parentZ parentW m j J s B L k p hj hs hk]
  simp

/-- A finite Boolean legality test, natural node bounds, and the existing
    precision guard suffice for the literal compiled scattering query. -/
theorem compile_query_correct (parentZ parentW : ∀ k, Fin 4 ⊕ Fin k)
    (m j J s B L k p : Nat) (hj : j≤J) (hs : s≤B)
    (hl : innerLegal (parentList parentZ m) (parentList parentW m) m (j : Int) (s : Int)=true)
    (hk : L+precisionGuard m (directionGuard m J B) 0≤k) :
    let data := EncodedPhysicalQuery.compile (input parentZ parentW m j s k p)
    0<data.1.1 ∧
    decodedMomenta data m=queryMomenta parentZ parentW j s k m ∧
    Admissible (decodedMomenta data m) (queryBasis parentZ parentW j s k m) ∧ data.2=p := by
  have hlegal := (innerLegal_correct parentZ parentW m (j : Int) (s : Int)).mp hl
  have hlegal' : PolynomialCurrentPath.Legal
      (RealSliceCurrent.Zpath hardZ hardW parentZ parentW (j : ℂ))
      (RealSliceCurrent.Wpath hardZ hardW parentZ parentW (j : ℂ)) m (s : ℂ) := by
    simpa only [Int.cast_natCast] using hlegal
  refine ⟨compile_denominator_positive parentZ parentW m j J s B L k p hj hs hk,
    compiledMomenta_eq parentZ parentW m j J s B L k p hj hs hk,?_,rfl⟩
  rw [compiledMomenta_eq parentZ parentW m j J s B L k p hj hs hk]
  exact query_admissible parentZ parentW m j J s B L k hj hs hlegal' hk

#print axioms compiledMomenta_eq
#print axioms compile_query_correct

#print axioms directions_correct
#print axioms compile_decode_query
#print axioms compile_denominator_positive
end Color.EncodedPhysicalQuerySemantics
