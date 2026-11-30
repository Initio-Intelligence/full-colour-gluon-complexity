import GluonHardness.MultiSoftInclusiveLimit
import GluonHardness.CurrentAmplitudeDensity

/-! Explicit finite-label transport from fixed-ambient ordered amplitudes to retained currents. -/
noncomputable section
namespace Color.RetainedOrderedAmplitude
open FourGluonSeed MultiSoftOrderedCurrent MultiSoftOrderedLimit MultiSoftPrefixes
open DepolarizationMixing DipoleWordBounds CurrentAmplitudeDensity RetainedGrowth ColorConservation
variable {m k : ℕ}

def prefixIndex (hk : k≤m) (i : Fin (4+k)) : Fin (4+m) := ⟨i.val,by omega⟩

def prefixEquiv (hk : k≤m) : (support m k) ≃ Fin (4+k) where
  toFun i := ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
  invFun i := ⟨prefixIndex hk i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩⟩
  left_inv i := by apply Subtype.ext; rfl
  right_inv i := rfl

theorem prefixEquiv_symm_val (hk : k≤m) (i : Fin (4+k)) :
    ((prefixEquiv hk).symm i).val=prefixIndex hk i := rfl

def restrict {α : Type*} (hk : k≤m) (f : Fin (4+m) → α) : Fin (4+k) → α := f ∘ prefixIndex hk

theorem restrict_update {α : Type*} (hk : k≤m) (f : Fin (4+m) → α) (i : Fin (4+k)) (b : α) :
    restrict hk (Function.update f (prefixIndex hk i) b)=Function.update (restrict hk f) i b := by
  funext j
  by_cases h : j=i
  · subst j; simp [restrict]
  · have hh : prefixIndex hk j≠prefixIndex hk i := by
      intro he
      have hv := congrArg (fun x : Fin (4+m) => x.val) he
      exact h (Fin.ext hv)
    simp only [restrict,Function.comp_apply,Function.update_of_ne h,Function.update_of_ne hh]

theorem restrict_init {α : Type*} (hk : k+1≤m) (f : Fin (4+m) → α) :
    Fin.init (n:=4+k) (restrict (k:=k+1) hk f)=restrict (k:=k) (show k≤m by omega) f := rfl

theorem restrict_last {α : Type*} (hk : k+1≤m) (f : Fin (4+m) → α) :
    restrict hk f (Fin.last (4+k))=f (RealDirectionGeneric.softLabel m ⟨k,by omega⟩) := rfl

def currentWeights (q : Fin m → R4) (E : Fin m → Fin 2 → R4) (hk : k<m) :
    Fin 2 → Fin (4+k) → ℂ :=
  fun b i => weight q (E ⟨k,hk⟩ b) ⟨k,hk⟩ (prefixIndex (show k≤m by omega) i)

def retainedAmplitude (q : Fin m → R4) (E : Fin m → Fin 2 → R4) :
    (k : ℕ) → k≤m → (Fin (4+k) → Fin 2) → StateConfiguration (4+k) → ℂ
  | 0, _, a, c => feynmanAmplitude (fun i => polarization i (a i)) c
  | k+1, hk, a, c => amplitudeStep (currentWeights q E (show k<m by omega))
      (retainedAmplitude q E k (show k≤m by omega)) a c

theorem configuration_inverse (r : ℕ) (x : StateConfiguration (r+1)) :
    (configurationSuccEquiv r).symm x=(Fin.init x,x (Fin.last r)) := rfl

theorem amplitudeStep_entry {r : ℕ} (u : Fin 2 → Fin r → ℂ)
    (A : (Fin r → Fin 2) → StateConfiguration r → ℂ)
    (a : Fin (r+1) → Fin 2) (c : StateConfiguration (r+1)) :
    amplitudeStep u A a c=
      -(∑ i : Fin r, u (a (Fin.last r)) i * ∑ b : ColorIndex,
        AdjointColor.adjointMatrix (c (Fin.last r)) (c i.castSucc) b *
          A (Fin.init a) (Function.update (Fin.init c) i b)) := by
  rw [amplitudeStep,currentMatrix_action]
  simp only [emittedVector,configuration_inverse,localAdjoint_action,Fin.init_def]

theorem orderedValue_eq_retained (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) : ∀ k (hk : k≤m) (c : Fin (4+m) → ColorIndex),
    orderedValue q E a k hk c=retainedAmplitude q E k hk (restrict hk a) (restrict hk c) := by
  intro k
  induction k with
  | zero => intro hk c; rfl
  | succ k ih =>
    intro hk c
    rw [orderedValue_succ,retainedAmplitude,amplitudeStep_entry,restrict_init,restrict_init,restrict_last]
    unfold currentAction
    congr 1
    rw [← (prefixEquiv (show k≤m by omega)).symm.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [prefixEquiv_symm_val,currentWeights]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [ih,restrict_update]
    rfl

#print axioms amplitudeStep_entry
#print axioms orderedValue_eq_retained
end Color.RetainedOrderedAmplitude
