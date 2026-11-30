import GluonHardness.PrescribedPhysicalAccess
import GluonHardness.SeedSignatureWords

namespace SourceCountingReduction.PhysicalSignatureAccess
open Turing.MultiTapeTM PrescribedOracleGrid PrescribedBatch PrescribedPhysicalAccess
open Color PrescribedSignatureWords SeedSignatureWords CoupledPrescribedMaps
open EncodedParentHierarchy GaussianInterpolationRuntime GaussianRecoveryRuntime RationalInterpolationRuntime
open SharedPhysicalQueryRuntime SplitPairSignatures RepeatedPairMoments

def word (pre : Bool) (b : ℕ) := if pre then PrescribedSignatureWords.prefixed b else splitWord b

def labels (pre right : Bool) (b : ℕ) : List ℕ :=
  (if pre then [if right then 1 else 0] else []) ++
    (1::List.replicate b (if right then 1 else 0))

def encoded (pre : Bool) (b L : ℕ) : Input := ((labels pre false b,labels pre true b),L)

theorem labels_eq (pre right : Bool) (b : ℕ) :
    parentList (parent (word pre b) right) (word pre b).length=labels pre right b := by
  let w := word pre b
  have hlen : (liftWord 2 w).length=w.length := by simp [liftWord]
  have aux : parentList (parent w right) w.length =
      w.map (fun a => if right then a.2.val else a.1.val) := by
    apply List.ext_getElem
    · simp [parentList]
    · intro k hk hk'
      have hk0 : k<w.length := by simpa only [List.length_map] using hk'
      have hk1 : k<(liftWord 2 w).length := hlen ▸ hk0
      simp only [parentList,List.getElem_ofFn,List.getElem_map,parent,SelectedWordLimit.originalParents,
        SameParentWord.wordParent]
      rw [List.getElem?_eq_getElem hk1]; simp only [Option.getD_some,liftWord,List.getElem_map]
      cases right <;> rfl
  rw [aux]; cases pre <;> cases right <;>
    simp [w,word,labels,PrescribedSignatureWords.prefixed,splitWord,probes]

theorem encoded_time (pre : Bool) : ComputableInPolyTime (fun z : ℕ×ℕ => encoded pre z.1 z.2)
    (encPair encUnary encUnary) inputEnc := by
  cases pre <;> unfold encoded labels <;> simp only [Bool.false_eq_true,Bool.true_eq,↓reduceIte,List.nil_append,List.cons_append] <;> fun_prop

noncomputable def signature (pre : Bool) (g : ℝ) (b : ℕ) : ℂ :=
  if pre then (3*(g:ℂ)^2)*(factor g)^(b+1)*Matrix.trace (E (K b)*twoParentSeed)
  else (3*(g:ℂ)^2)*(factor g)^b*Matrix.trace (K b*twoParentSeed)

theorem identification (pre : Bool) (g : ℝ) (b : ℕ) :
    Matrix.trace (sequence g (parent (word pre b) false) (parent (word pre b) true)
        FourGluonSeed.seed (word pre b).length)=signature pre g b := by
  cases pre
  · exact SeedSignatureWords.split g b
  · exact SeedSignatureWords.prefixed g b

theorem access (g : ℝ) (hg : g≠0) (ha : IsAlgebraic ℚ g) (pre : Bool) :
    ∃ (ask : ℕ×ℕ → List (List SharedPhysicalQuery.Query)) (decode : (ℕ×ℕ)×Responses → GaussianFraction),
      ComputableInPolyTime ask (encPair encUnary encUnary) (encList (encList queryEncoding)) ∧
      ComputableInPolyTime decode (encPair (encPair encUnary encUnary) respEnc) gaussianEncoding ∧
      ∀ b L, (∀ q∈(ask (b,L)).flatten,0<q.1.1 ∧ ∃ E,RealSliceFiniteQuery.Admissible
          (EncodedPhysicalQuerySemantics.decodedMomenta q (word pre b).length) E) ∧
        ∀ f : SharedPhysicalQuery.Query → Fraction,
          (∀ q∈(ask (b,L)).flatten,FixedCouplingPhysicalEvaluator.Accurate g q (f q)) →
          let y := decode ((b,L),(ask (b,L)).map (List.map f))
          Valid y ∧ ‖complexValue y-signature pre g b‖≤(1/2:ℝ)^L := by
  obtain ⟨A,D,hA,hD,H⟩ := exists_scheme g hg ha
  refine ⟨fun z => A (encoded pre z.1 z.2),fun z => D (encoded pre z.1.1 z.1.2,z.2),
    hA.comp (encoded_time pre),hD.comp (((encoded_time pre).comp (.fst _ _)).prod (.snd _ _)),?_⟩
  intro b L
  have h := H (parent (word pre b) false) (parent (word pre b) true) (word pre b).length L
  simp only [input,labels_eq,identification] at h
  exact ⟨fun q hq => (h.1 q hq).2,h.2⟩

end SourceCountingReduction.PhysicalSignatureAccess
