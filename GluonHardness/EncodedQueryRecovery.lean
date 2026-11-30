import GluonHardness.EncodedNodeRecovery
import GluonHardness.EncodedPhysicalQuerySemantics
import GluonHardness.EncodedSeedScheduleCorrect

/-! Literal scan nodes, literal compiled physical queries, and selected-trace recovery. -/
noncomputable section
namespace Color.EncodedQueryRecovery
open EncodedParentCoordinates EncodedParentHierarchy EncodedSeedCoordinates
open EncodedNodeRecovery EncodedPhysicalQuerySemantics RealSliceFiniteQuery
open SeedAngularCurrent SeedSelectedSchedule

/-- The physical query data at a literal bounded-scan grid entry. -/
def query (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n k p : ℕ)
    (i : Fin (outerCount n)) (a : Fin (innerCount n)) : SharedPhysicalQuery.Query :=
  EncodedPhysicalQuery.compile (input pz pw n (outer pz pw n i) (inner pz pw n i a) k p)

/-- The physical norm of the actual decoded compiled data. -/
def value (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n k p : ℕ)
    (i : Fin (outerCount n)) (a : Fin (innerCount n)) : ℝ :=
  TreeInclusiveObservable.squaredNorm (decodedMomenta (query pz pw n k p i a) n)
    (queryBasis pz pw (outer pz pw n i) (inner pz pw n i a) k n) 0

def recovered (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n k : ℕ)
    (answers : Fin (outerCount n) → Fin (innerCount n) → ℝ) : ℂ :=
  SeedRealCurrentRecovery.recovered pz pw n (outer pz pw n)
    (fun i a => (inner pz pw n i a : ℂ))
    (fun i a => SeedOracleRecovery.rescaleAnswer n k (answers i a))

theorem query_correct (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (hk : L+SeedPhysicalRecovery.softGuard n≤k)
    (i : Fin (outerCount n)) (a : Fin (innerCount n)) :
    0<(query pz pw n k p i a).1.1 ∧
    decodedMomenta (query pz pw n k p i a) n=
      queryMomenta pz pw (outer pz pw n i) (inner pz pw n i a) k n ∧
    Admissible (decodedMomenta (query pz pw n k p i a) n)
      (queryBasis pz pw (outer pz pw n i) (inner pz pw n i a) k n) ∧
    (query pz pw n k p i a).2=p := by
  have hl := (inner_spec pz pw n i a).2
  have hb : innerLegal (parentList pz n) (parentList pw n) n
      (outer pz pw n i : ℤ) (inner pz pw n i a : ℤ)=true :=
    (innerLegal_correct pz pw n _ _).mpr (by simpa only [Int.cast_natCast] using hl)
  exact compile_query_correct pz pw n (outer pz pw n i) (2*outerCount n)
    (inner pz pw n i a) (2*innerCount n) L k p
    (outer_spec pz pw n i).1 (inner_spec pz pw n i a).1 hb
    (by
      change L+MultiSoftAmplitudePrecision.precisionGuard n (SeedPhysicalRecovery.directionBits n) 0≤k
      unfold SeedPhysicalRecovery.softGuard at hk
      omega)

theorem value_eq (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (hk : L+SeedPhysicalRecovery.softGuard n≤k)
    (i : Fin (outerCount n)) (a : Fin (innerCount n)) :
    value pz pw n k p i a=
      SeedOracleRecovery.rawValue pz pw n (outer pz pw n i) (inner pz pw n i a) k := by
  unfold value SeedOracleRecovery.rawValue
  rw [(query_correct pz pw n L k p hk i a).2.1]

/-- Relative answers refer to the norm of the compiled momentum data, not an
    independently supplied ideal query. -/
theorem oracle_error (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (hk : L+SeedPhysicalRecovery.softGuard n≤k)
    (hp : L+SeedOracleRecovery.oracleGuard n≤p)
    (answers : Fin (outerCount n) → Fin (innerCount n) → ℝ)
    (ha : ∀ i a, |answers i a-value pz pw n k p i a|≤
      (1/2 : ℝ)^p*value pz pw n k p i a) :
    ‖recovered pz pw n k answers-
      Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2 : ℝ)^L := by
  apply EncodedNodeRecovery.oracle_error pz pw n L k p hk hp answers
  intro i a
  simpa only [value_eq pz pw n L k p hk i a] using ha i a

theorem queries_and_recovery (pz pw : ∀ k, Fin 4 ⊕ Fin k) (n L k p : ℕ)
    (hk : L+SeedPhysicalRecovery.softGuard n≤k)
    (hp : L+SeedOracleRecovery.oracleGuard n≤p) :
    (∀ i a, 0<(query pz pw n k p i a).1.1 ∧
      Admissible (decodedMomenta (query pz pw n k p i a) n)
        (queryBasis pz pw (outer pz pw n i) (inner pz pw n i a) k n) ∧
      (query pz pw n k p i a).2=p) ∧
    (∀ answers : Fin (outerCount n) → Fin (innerCount n) → ℝ,
      (∀ i a, |answers i a-value pz pw n k p i a|≤(1/2 : ℝ)^p*value pz pw n k p i a) →
      ‖recovered pz pw n k answers-
        Matrix.trace (AngularCurrentLimit.selectedEvolution pz pw FourGluonSeed.seed n)‖≤(1/2 : ℝ)^L) := by
  constructor
  · intro i a
    have h := query_correct pz pw n L k p hk i a
    exact ⟨h.1,h.2.2⟩
  · exact oracle_error pz pw n L k p hk hp

/-- The query core can use the literal generated finite schedule arrays. -/
theorem schedule_query_eq (g mix k p : ℕ) (w : List (Fin (4+g) × Fin (4+g)))
    (i : Fin (outerCount (scheduleLength g mix w)))
    (a : Fin (innerCount (scheduleLength g mix w))) :
    query (scheduleParent g mix w false) (scheduleParent g mix w true)
      (scheduleLength g mix w) k p i a =
    EncodedPhysicalQuery.compile
      (((EncodedSeedSchedule.parentZ g mix (EncodedSeedScheduleCorrect.encodeWord w),
         EncodedSeedSchedule.parentW g mix (EncodedSeedScheduleCorrect.encodeWord w)),
        (scheduleLength g mix w,
          ((outer (scheduleParent g mix w false) (scheduleParent g mix w true) (scheduleLength g mix w) i : ℤ),
           (inner (scheduleParent g mix w false) (scheduleParent g mix w true) (scheduleLength g mix w) i a : ℤ)))),
        (k,p)) := by
  rw [EncodedSeedScheduleCorrect.parentZ_correct,EncodedSeedScheduleCorrect.parentW_correct]
  rfl

/-- Specialization to the actual growth/mixing/observable schedule, retaining
    its exact normalization rather than assuming a freely supplied density. -/
theorem schedule_oracle_error (g mix L k p : ℕ) (w : List (Fin (4+g) × Fin (4+g)))
    (hk : L+SeedPhysicalRecovery.softGuard (scheduleLength g mix w)≤k)
    (hp : L+SeedOracleRecovery.oracleGuard (scheduleLength g mix w)≤p)
    (answers : Fin (outerCount (scheduleLength g mix w)) → Fin (innerCount (scheduleLength g mix w)) → ℝ)
    (ha : ∀ i a, |answers i a-value (scheduleParent g mix w false) (scheduleParent g mix w true)
      (scheduleLength g mix w) k p i a|≤(1/2 : ℝ)^p*
      value (scheduleParent g mix w false) (scheduleParent g mix w true) (scheduleLength g mix w) k p i a) :
    ‖recovered (scheduleParent g mix w false) (scheduleParent g mix w true) (scheduleLength g mix w) k answers-
      (6 : ℂ)^(g+(4+g)*mix)*Matrix.trace
        ((LocalChannelPass.localPass (4+g))^[mix] (FourGluonSeed.grownSeed g)*DipoleWordBounds.wordObservable w)‖≤
      (1/2 : ℝ)^L := by
  have h := oracle_error (scheduleParent g mix w false) (scheduleParent g mix w true)
    (scheduleLength g mix w) L k p hk hp answers ha
  rw [schedule_trace] at h
  exact h

#print axioms query_correct
#print axioms value_eq
#print axioms oracle_error
#print axioms queries_and_recovery
#print axioms schedule_query_eq
#print axioms schedule_oracle_error
end Color.EncodedQueryRecovery
