import GluonHardness.SameParentWord

noncomputable section
namespace Color.CoupledPrescribedMaps
open DepolarizationMixing DipoleWordBounds DipoleDuality RetainedGrowth RetainedWordTrace
open AngularCurrentLimit MetricCurrentEvolution ColorConservation
open Filter
open scoped Topology

def factor (g : ℝ) : ℂ := (g:ℂ)^2/2
def emit {r : ℕ} (g : ℝ) (i j : Fin r) (ρ : StateMatrix r) := factor g • retainedSelected i j ρ

theorem same_parent {r : ℕ} (g : ℝ) (i : Fin r) (ρ : StateMatrix r) :
    emit g i i ρ=(3*(g:ℂ)^2) • retainSplit i ρ := by
  rw [retainSplit_eq_emission,smul_smul]
  change factor g • retainedEmission i ρ=_; congr 1; unfold factor; ring

theorem linear {r : ℕ} (i j : Fin r) (z : ℂ) (ρ : StateMatrix r) :
    retainedSelected i j (z • ρ)=z • retainedSelected i j ρ := by
  ext x y
  simp [retainedSelected,emissionDensity,mul_smul_comm,smul_mul_assoc,mul_add]

def sequence {h : ℕ} (g : ℝ) (p q : ∀ k,Fin h ⊕ Fin k) (ρ : StateMatrix h) : (m : ℕ) → StateMatrix (h+m)
  | 0 => ρ
  | m+1 => emit g (selectedIndex p m) (selectedIndex q m) (sequence g p q ρ m)

theorem normalization {h : ℕ} (g : ℝ) (p q : ∀ k,Fin h ⊕ Fin k) (ρ : StateMatrix h) (m : ℕ) :
    sequence g p q ρ m=(factor g)^m • selectedEvolution p q ρ m := by
  induction m with
  | zero => simp [sequence,selectedEvolution]
  | succ m ih => rw [sequence,emit,ih,linear,smul_smul,pow_succ']; rfl

theorem residue {h : ℕ} (g : ℝ) (z w : Fin h → ℂ) (p q : ∀ k,Fin h ⊕ Fin k) (ρ : StateMatrix h)
    (hc : ∀ a,totalCharge h a*ρ=0 ∧ ρ*totalCharge h a=0) (hz : Function.Injective z) (hw : Function.Injective w) (m : ℕ) :
    Tendsto (fun u : ℂ => (u^(m*(m+1))*(g:ℂ)^(2*m)) • metricEvolution z w p q ρ m u)
      (𝓝[≠] 0) (𝓝 (sequence g p q ρ m)) := by
  rw [normalization]
  have hh := (scaled_metricEvolution_tendsto z w p q ρ hc hz hw m).const_smul ((factor g)^m)
  convert hh using 1
  funext u; rw [smul_smul]; congr 1
  unfold factor; rw [div_pow,pow_mul (g:ℂ) 2 m]; field_simp

theorem traceLast_smul {r} (z : ℂ) (ρ : StateMatrix (r+1)) :
    traceLast r (z • ρ)=z • traceLast r ρ := by
  ext x y; simp [traceLast,SpectatorTrace.traceOut,splitMatrix,Finset.mul_sum]

theorem emit_trace {r : ℕ} (g : ℝ) (i j : Fin r) (ρ : StateMatrix r) :
    traceLast r (emit g i j ρ)=factor g • dipoleMap i j ρ := by
  rw [emit,traceLast_smul,traceLast_selected]

theorem unused {r : ℕ} (g : ℝ) (i j : Fin r) (w : List (Fin r×Fin r)) (ρ : StateMatrix r) :
    Matrix.trace ((factor g)^w.length • densityWord (w.map (fun ij => (ij.1.castSucc,ij.2.castSucc))) (emit g i j ρ)) =
      (factor g)^(w.length+1)*Matrix.trace (wordObservable ((i,j)::w)*ρ) := by
  rw [emit,SameParentWord.densityWord_smul,smul_smul,Matrix.trace_smul,selected_then_supported_word_trace,pow_succ]
  rfl

end Color.CoupledPrescribedMaps
