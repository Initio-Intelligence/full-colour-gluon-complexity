import GluonHardness.PrescribedSignatureWords
import GluonHardness.SeedSelectedSchedule

noncomputable section
namespace Color.SeedSignatureWords
open CoupledPrescribedMaps PrescribedSignatureWords RetainedWordTrace SelectedWordLimit SameParentWord
open DipoleWordBounds DepolarizationMixing DipoleDuality FourGluonSeed
open AdjointColor SplitPairSignatures RepeatedPairMoments

def liftWord (s : ℕ) (w : List (Fin 2 × Fin 2)) :=
  w.map (fun ij => (oldSite 2 s ij.1,oldSite 2 s ij.2))

theorem reduced_word (s : ℕ) (w : List (Fin 2 × Fin 2)) (ρ : StateMatrix (2+s)) :
    traceTail 2 s (densityWord (liftWord s w) ρ)=densityWord w (traceTail 2 s ρ) := by
  induction w generalizing ρ with
  | nil => rfl
  | cons a w ih =>
    change traceTail 2 s (densityWord (liftWord s w) (dipoleMap (oldSite 2 s a.1) (oldSite 2 s a.2) ρ))=_
    rw [ih,traceTail_dipole]; rfl

def parent (w : List (Fin 2 × Fin 2)) (right : Bool) : ∀ k,Fin 4 ⊕ Fin k :=
  originalParents (fun k => let a := wordParent (liftWord 2 w) 0 k; if right then a.2 else a.1)

theorem seed_measure (g : ℝ) (w : List (Fin 2 × Fin 2)) :
    Matrix.trace (sequence g (parent w false) (parent w true) seed w.length)=
      measured g w (traceTail 2 2 seed) := by
  rw [normalization,Matrix.trace_smul]
  have hl : (liftWord 2 w).length=w.length := by simp [liftWord]
  have hw := prefixWord_schedule (liftWord 2 w) 0 _ (le_refl _)
  rw [List.take_length,hl] at hw
  unfold parent; simp only [Bool.false_eq_true,↓reduceIte,Bool.true_eq,selectedEvolution_trace,hw]
  rw [word_trace_duality,←traceTail_trace 2 2 (densityWord (liftWord 2 w) seed),reduced_word,←word_trace_duality]
  unfold measured
  rw [retainedWord_trace (r:=2) w (⟨0,traceTail 2 2 seed⟩ : GrowingState 2)]; rfl

def twoParentSeed := reindex (traceTail 2 2 seed)

theorem split (g : ℝ) (b : ℕ) :
    Matrix.trace (sequence g (parent (splitWord b) false) (parent (splitWord b) true) seed (splitWord b).length)=
      (3*(g:ℂ)^2)*(factor g)^b * Matrix.trace (K b*twoParentSeed) := by
  rw [seed_measure,split_signature]; rfl

theorem prefixed (g : ℝ) (b : ℕ) :
    Matrix.trace (sequence g (parent (PrescribedSignatureWords.prefixed b) false)
      (parent (PrescribedSignatureWords.prefixed b) true) seed (PrescribedSignatureWords.prefixed b).length)=
      (3*(g:ℂ)^2)*(factor g)^(b+1)*Matrix.trace (E (K b)*twoParentSeed) := by
  rw [seed_measure,prefixed_signature]; rfl

end Color.SeedSignatureWords
