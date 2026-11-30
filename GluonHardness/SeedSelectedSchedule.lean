import GluonHardness.SameParentWord
import GluonHardness.SeedColorReduction

/-! Explicit retained-color parent schedules from the actual four-gluon seed. -/
noncomputable section
namespace Color.SeedSelectedSchedule
open DipoleWordBounds DepolarizationMixing RetainedGrowth AngularCurrentLimit
open RetainedWordTrace DipoleDuality SelectedWordLimit SameParentWord
open SeedColorReduction

 theorem castState_selected {r s : ℕ} (e : r=s) (i j : Fin r) (ρ : StateMatrix r) :
    castState (congrArg Nat.succ e) (retainedSelected i j ρ) =
      retainedSelected (Fin.cast e i) (Fin.cast e j) (castState e ρ) := by
  subst s
  rfl

 theorem castState_smul {r s : ℕ} (e : r=s) (c : ℂ) (ρ : StateMatrix r) :
    castState e (c • ρ) = c • castState e ρ := by subst s; rfl

 theorem castState_trace {r s : ℕ} (e : r=s) (ρ : StateMatrix r) :
    Matrix.trace (castState e ρ) = Matrix.trace ρ := by subst s; rfl

/-- Restart a literal parent sequence after a retained prefix. -/
def restartParent {h : ℕ} (p : ∀ n, Fin h ⊕ Fin n) (g : ℕ) :
    ∀ n, Fin (h+g) ⊕ Fin n := fun n =>
  finSumFinEquiv.symm (Fin.cast (Nat.add_assoc h g n).symm (selectedIndex p (g+n)))

 theorem selectedEvolution_restart {h : ℕ} (p q : ∀ n, Fin h ⊕ Fin n)
    (ρ : StateMatrix h) (g n : ℕ) :
    castState (Nat.add_assoc h g n).symm (selectedEvolution p q ρ (g+n)) =
      selectedEvolution (restartParent p g) (restartParent q g)
        (selectedEvolution p q ρ g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change castState (congrArg Nat.succ (Nat.add_assoc h g n).symm) (retainedSelected (selectedIndex p (g+n)) (selectedIndex q (g+n))
      (selectedEvolution p q ρ (g+n))) = _
    rw [castState_selected (Nat.add_assoc h g n).symm, ih, selectedEvolution]
    simp only [selectedIndex, restartParent, Equiv.apply_symm_apply]

/-- Site zero grows the seed; afterwards an arbitrary old-site schedule is used. -/
def growthParent (g : ℕ) (p : ℕ → Fin (4+g)) : ∀ n, Fin 4 ⊕ Fin n := fun n =>
  finSumFinEquiv.symm (if hn : n < g then ⟨0,by omega⟩ else
    ⟨(p (n-g)).val, by have := (p (n-g)).isLt; omega⟩)

 theorem growthIndex_before (g : ℕ) (p : ℕ → Fin (4+g)) (n : ℕ) (hn : n<g) :
    selectedIndex (growthParent g p) n = ⟨0,by omega⟩ := by
  simp [selectedIndex, growthParent, hn]

 theorem growthIndex_after (g n : ℕ) (p : ℕ → Fin (4+g)) :
    Fin.cast (Nat.add_assoc 4 g n).symm (selectedIndex (growthParent g p) (g+n)) =
      oldSite (4+g) n (p n) := by
  apply Fin.ext
  have ho : ∀ n (i : Fin (4+g)), (oldSite (4+g) n i).val = i.val := by
    intro n i
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  simp [selectedIndex, growthParent, show ¬g+n<g by omega, ho]

 theorem growth_restart (g : ℕ) (p : ℕ → Fin (4+g)) :
    restartParent (growthParent g p) g = originalParents p := by
  funext n
  apply finSumFinEquiv.injective
  simpa [restartParent, selectedIndex] using
    (growthIndex_after g n p).trans (selectedIndex_original p n).symm

 theorem growth_prefix (g : ℕ) (p q : ℕ → Fin (4+g)) (ρ : StateMatrix 4)
    (n : ℕ) (hn : n≤g) :
    selectedEvolution (growthParent g p) (growthParent g q) ρ n =
      emissionGrowth (by omega) ρ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectedEvolution, growthIndex_before g p n (by omega),
      growthIndex_before g q n (by omega), ih (by omega)]
    rfl

 theorem emissionGrowth_eq (ρ : StateMatrix 4) (g : ℕ) :
    emissionGrowth (by omega) ρ g = (6 : ℂ)^g • growFour ρ g := by
  rw [growFour, grow_eq_normalized_emission, smul_smul, ← mul_pow]
  norm_num

 theorem growth_word_trace (g : ℕ) (w : List (Fin (4+g) × Fin (4+g)))
    (ρ : StateMatrix 4) :
    Matrix.trace (selectedEvolution
      (growthParent g (fun n => (wordParent w ⟨0,by omega⟩ n).1))
      (growthParent g (fun n => (wordParent w ⟨0,by omega⟩ n).2)) ρ (g+w.length)) =
      (6 : ℂ)^g * Matrix.trace (wordObservable w * growFour ρ g) := by
  rw [← castState_trace (Nat.add_assoc 4 g w.length).symm,
    selectedEvolution_restart, growth_restart, growth_restart, growth_prefix g _ _ ρ g (le_refl _),
    emissionGrowth_eq, selectedEvolution_trace, prefixWord_schedule w _ w.length (le_refl _),
    List.take_length, mul_smul_comm, Matrix.trace_smul]
  rfl

/-- Chronological schedule: grow, mix, then evaluate the specified observable word. -/
def scheduleParent (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g)))
    (right : Bool) : ∀ n, Fin 4 ⊕ Fin n :=
  growthParent g (fun n => let ij := wordParent (mixingWord (4+g) k ++ w) ⟨0,by omega⟩ n
                          if right then ij.2 else ij.1)

def scheduleLength (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) : ℕ :=
  g+(4+g)*k+w.length

 theorem trace_evolution_congr {h : ℕ} (p q : ∀ n, Fin h ⊕ Fin n)
    (ρ : StateMatrix h) (n n' : ℕ) (e : n=n') :
    Matrix.trace (selectedEvolution p q ρ n) = Matrix.trace (selectedEvolution p q ρ n') := by
  subst n'
  rfl

 theorem schedule_trace (g k : ℕ) (w : List (Fin (4+g) × Fin (4+g))) :
    Matrix.trace (selectedEvolution (scheduleParent g k w false) (scheduleParent g k w true)
      FourGluonSeed.seed (scheduleLength g k w)) =
      (6 : ℂ)^(g+(4+g)*k) * Matrix.trace
        ((LocalChannelPass.localPass (4+g))^[k] (FourGluonSeed.grownSeed g) * wordObservable w) := by
  have h := growth_word_trace g (mixingWord (4+g) k ++ w) FourGluonSeed.seed
  change Matrix.trace (selectedEvolution
    (growthParent g (fun n => (wordParent (mixingWord (4+g) k ++ w) ⟨0,by omega⟩ n).1))
    (growthParent g (fun n => (wordParent (mixingWord (4+g) k ++ w) ⟨0,by omega⟩ n).2))
    FourGluonSeed.seed (g+(4+g)*k+w.length)) = _
  calc
    _ = Matrix.trace (selectedEvolution _ _ FourGluonSeed.seed
        (g+(mixingWord (4+g) k ++ w).length)) :=
      trace_evolution_congr _ _ _ _ _ (by simp [mixingWord_length, Nat.add_assoc])
    _ = _ := by
      rw [h, mixing_word_observable, ← mul_assoc, ← pow_add, Matrix.trace_mul_comm]
      rfl

 theorem seedAt_four_add (g : ℕ) : seedAt (4+g) (by omega) = FourGluonSeed.grownSeed g := by
  have transport (a b : ℕ) (e : a=b) :
      castState (congrArg (fun n => 4+n) e) (FourGluonSeed.grownSeed a) =
        FourGluonSeed.grownSeed b := by subst b; rfl
  exact transport (4+g-4) g (by omega)

/-- Arbitrary required site count, with concrete parent functions constructed above. -/
 theorem exists_schedule (r : ℕ) (hr : 4≤r) (k : ℕ) (w : List (Fin r × Fin r)) :
    ∃ p q : ∀ n, Fin 4 ⊕ Fin n,
      Matrix.trace (selectedEvolution p q FourGluonSeed.seed (r-4+r*k+w.length)) =
        (6 : ℂ)^(r-4+r*k) * Matrix.trace
          ((LocalChannelPass.localPass r)^[k] (seedAt r hr) * wordObservable w) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨scheduleParent g k w false, scheduleParent g k w true, ?_⟩
  rw [trace_evolution_congr _ _ _ _ (scheduleLength g k w) (by unfold scheduleLength; omega)]
  simpa only [Nat.add_sub_cancel_left, seedAt_four_add] using schedule_trace g k w

/-- Literal coloring-query specialization, with no free density premise. -/
theorem query_schedule (m : ℕ) (hm : 0<m) (i : Fin (GadgetSelection.queryCount m))
    (k : ℕ) (w : List (Fin (ColorWordReduction.queryVertices m i) ×
      Fin (ColorWordReduction.queryVertices m i))) :
    ∃ p q : ∀ n, Fin 4 ⊕ Fin n,
      Matrix.trace (selectedEvolution p q FourGluonSeed.seed
        (ColorWordReduction.queryVertices m i-4+ColorWordReduction.queryVertices m i*k+w.length)) =
      (6 : ℂ)^(ColorWordReduction.queryVertices m i-4+ColorWordReduction.queryVertices m i*k) *
        Matrix.trace ((LocalChannelPass.localPass (ColorWordReduction.queryVertices m i))^[k]
          (querySeed m hm i) * wordObservable w) := by
  exact exists_schedule _ (queryVertices_ge_four m hm i) k w

#print axioms selectedEvolution_restart
#print axioms growth_word_trace
#print axioms schedule_trace
#print axioms exists_schedule
#print axioms query_schedule
end Color.SeedSelectedSchedule
