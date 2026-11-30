import GluonHardness.AngularLimit
import GluonHardness.SoftCurrentKernel
import GluonHardness.RetainedGrowth
import Mathlib.Topology.Instances.Matrix

/-! Actual retained current maps under the prescribed angular hierarchy.
These are current-level limits, not physical-oracle access or bit bounds. -/
noncomputable section
namespace Color.AngularCurrentLimit
open SoftCurrentKernel DipoleWordBounds DipoleDuality DepolarizationMixing RetainedGrowth
open Filter
open scoped Topology BigOperators

def retainedCross {r : ℕ} (A B : Fin r → ℂ) (ρ : StateMatrix r) : StateMatrix (r+1) :=
  fun x y => let X := (configurationSuccEquiv r).symm x
             let Y := (configurationSuccEquiv r).symm y
             block (fun i j => A i*B j+B i*A j) ρ X.2 Y.2 X.1 Y.1

def retainedSelected {r : ℕ} (p q : Fin r) (ρ : StateMatrix r) : StateMatrix (r+1) :=
  (emissionDensity p q ρ).submatrix (configurationSuccEquiv r).symm (configurationSuccEquiv r).symm

def delta {r : ℕ} (p : Fin r) (i : Fin r) : ℂ := if i=p then 1 else 0

theorem retainedCross_delta {r : ℕ} (p q : Fin r) (ρ : StateMatrix r) :
    retainedCross (delta p) (delta q) ρ = retainedSelected p q ρ := by
  ext x y
  simp [retainedCross,retainedSelected,block,delta,emissionDensity,
    add_smul,Finset.sum_add_distrib,ite_smul,Matrix.add_apply]

theorem block_cross_tendsto {α : Type*} {F : Filter α} {r : ℕ}
    (A B : α → Fin r → ℂ) (ρ : α → StateMatrix r)
    (A₀ B₀ : Fin r → ℂ) (ρ₀ : StateMatrix r)
    (hA : ∀ i, Tendsto (fun u => A u i) F (𝓝 (A₀ i)))
    (hB : ∀ i, Tendsto (fun u => B u i) F (𝓝 (B₀ i)))
    (hρ : Tendsto ρ F (𝓝 ρ₀)) (a b : ColorIndex) :
    Tendsto (fun u => block (fun i j => A u i*B u j+B u i*A u j) (ρ u) a b) F
      (𝓝 (block (fun i j => A₀ i*B₀ j+B₀ i*A₀ j) ρ₀ a b)) := by
  unfold block
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((hA i |>.mul (hB j)).add ((hB i).mul (hA j))).smul
    ((tendsto_const_nhds.mul hρ).mul tendsto_const_nhds)

theorem retainedCross_tendsto {α : Type*} {F : Filter α} {r : ℕ}
    (A B : α → Fin r → ℂ) (ρ : α → StateMatrix r)
    (A₀ B₀ : Fin r → ℂ) (ρ₀ : StateMatrix r)
    (hA : ∀ i, Tendsto (fun u => A u i) F (𝓝 (A₀ i)))
    (hB : ∀ i, Tendsto (fun u => B u i) F (𝓝 (B₀ i)))
    (hρ : Tendsto ρ F (𝓝 ρ₀)) :
    Tendsto (fun u => retainedCross (A u) (B u) (ρ u)) F (𝓝 (retainedCross A₀ B₀ ρ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro y
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (block_cross_tendsto A B ρ A₀ B₀ ρ₀ hA hB hρ
      ((configurationSuccEquiv r).symm x).2 ((configurationSuccEquiv r).symm y).2)
      ((configurationSuccEquiv r).symm x).1) ((configurationSuccEquiv r).symm y).1

#print axioms retainedCross_delta
#print axioms retainedCross_tendsto

def selectedIndex {h : ℕ} (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (k : ℕ) : Fin (h+k) :=
  finSumFinEquiv (parent k)

def hierarchyWeight {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (k : ℕ) (u : ℂ) (i : Fin (h+k)) : ℂ :=
  u^(k+1)/((AngularHierarchy.softCoordinate hard parent k).eval u-
    (AngularHierarchy.earlierCoordinate hard parent (finSumFinEquiv.symm i)).eval u)

theorem hierarchyWeight_tendsto {h : ℕ} (hard : Fin h → ℂ)
    (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (hh : Function.Injective hard)
    (k : ℕ) (i : Fin (h+k)) :
    Tendsto (fun u => hierarchyWeight hard parent k u i) (𝓝[≠] 0)
      (𝓝 (delta (selectedIndex parent k) i)) := by
  have ht := AngularLimit.recursive_ratio_tendsto_delta hard parent hh k (finSumFinEquiv.symm i)
  have he : (if finSumFinEquiv.symm i = parent k then (1 : ℂ) else 0) =
      delta (selectedIndex parent k) i := by
    by_cases hi : i = finSumFinEquiv (parent k)
    · have hs : finSumFinEquiv.symm i = parent k := (Equiv.symm_apply_eq finSumFinEquiv).mpr hi
      have hd : delta (selectedIndex parent k) i = 1 := by
        unfold delta
        exact ite_eq_left (show i = selectedIndex parent k from hi)
      rw [ite_eq_left hs,hd]
    · have hs : finSumFinEquiv.symm i ≠ parent k :=
        fun he => hi ((Equiv.symm_apply_eq finSumFinEquiv).mp he)
      have hd : delta (selectedIndex parent k) i = 0 := by
        unfold delta
        exact ite_eq_right (show i ≠ selectedIndex parent k from hi)
      rw [ite_eq_right hs,hd]
  rw [he] at ht
  exact ht

def normalizedEvolution {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h) :
    (n : ℕ) → ℂ → StateMatrix (h+n)
  | 0,_ => ρ₀
  | n+1,u => retainedCross (hierarchyWeight hardZ parentZ n u)
      (hierarchyWeight hardW parentW n u) (normalizedEvolution hardZ hardW parentZ parentW ρ₀ n u)

def selectedEvolution {h : ℕ} (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k)
    (ρ₀ : StateMatrix h) : (n : ℕ) → StateMatrix (h+n)
  | 0 => ρ₀
  | n+1 => retainedSelected (selectedIndex parentZ n) (selectedIndex parentW n)
      (selectedEvolution parentZ parentW ρ₀ n)

/-- Every earlier emitter is included before taking the prescribed-parent limit.
All new colors are retained, so no unsupported marginal conservation is used. -/
theorem normalizedEvolution_tendsto {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) (n : ℕ) :
    Tendsto (normalizedEvolution hardZ hardW parentZ parentW ρ₀ n) (𝓝[≠] 0)
      (𝓝 (selectedEvolution parentZ parentW ρ₀ n)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    have ht := retainedCross_tendsto (hierarchyWeight hardZ parentZ n)
      (hierarchyWeight hardW parentW n) (normalizedEvolution hardZ hardW parentZ parentW ρ₀ n)
      (delta (selectedIndex parentZ n)) (delta (selectedIndex parentW n))
      (selectedEvolution parentZ parentW ρ₀ n)
      (hierarchyWeight_tendsto hardZ parentZ hZ n) (hierarchyWeight_tendsto hardW parentW hW n) ih
    simpa only [normalizedEvolution,selectedEvolution,retainedCross_delta] using ht

#print axioms hierarchyWeight_tendsto
#print axioms normalizedEvolution_tendsto

theorem retainedCross_scale {r : ℕ} (c d e : ℂ) (A B : Fin r → ℂ) (ρ : StateMatrix r) :
    retainedCross (fun i => c*A i) (fun i => d*B i) (e • ρ) =
      (c*d*e) • retainedCross A B ρ := by
  ext x y
  simp only [retainedCross,block,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def rawWeight {h : ℕ} (hard : Fin h → ℂ) (parent : ∀ k : ℕ, Fin h ⊕ Fin k)
    (k : ℕ) (u : ℂ) (i : Fin (h+k)) : ℂ :=
  1/((AngularHierarchy.softCoordinate hard parent k).eval u-
    (AngularHierarchy.earlierCoordinate hard parent (finSumFinEquiv.symm i)).eval u)

theorem hierarchyWeight_eq_scaled {h : ℕ} (hard : Fin h → ℂ)
    (parent : ∀ k : ℕ, Fin h ⊕ Fin k) (k : ℕ) (u : ℂ) :
    hierarchyWeight hard parent k u = fun i => u^(k+1)*rawWeight hard parent k u i := by
  funext i
  simp [hierarchyWeight,rawWeight,div_eq_mul_inv]

/-- Actual unscaled symmetric chiral-current evolution, including factor1/2 per emission. -/
def rawEvolution {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h) :
    (n : ℕ) → ℂ → StateMatrix (h+n)
  | 0,_ => ρ₀
  | n+1,u => (1/2 : ℂ) • retainedCross (rawWeight hardZ parentZ n u)
      (rawWeight hardW parentW n u) (rawEvolution hardZ hardW parentZ parentW ρ₀ n u)

theorem normalizedEvolution_eq_scaled {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h) (n : ℕ) (u : ℂ) :
    normalizedEvolution hardZ hardW parentZ parentW ρ₀ n u =
      ((2 : ℂ)^n*u^(n*(n+1))) • rawEvolution hardZ hardW parentZ parentW ρ₀ n u := by
  induction n with
  | zero => simp [normalizedEvolution,rawEvolution]
  | succ n ih =>
    rw [normalizedEvolution,hierarchyWeight_eq_scaled,hierarchyWeight_eq_scaled,ih]
    rw [retainedCross_scale (u^(n+1)) (u^(n+1)) ((2 : ℂ)^n*u^(n*(n+1)))
      (rawWeight hardZ parentZ n u) (rawWeight hardW parentW n u)
      (rawEvolution hardZ hardW parentZ parentW ρ₀ n u)]
    simp only [rawEvolution,smul_smul]
    congr 1
    have hn : (n+1)+(n+1)+n*(n+1) = (n+1)*(n+1+1) := by ring
    calc
      u^(n+1)*u^(n+1)*((2 : ℂ)^n*u^(n*(n+1))) =
          (2 : ℂ)^n*u^((n+1)+(n+1)+n*(n+1)) := by simp only [pow_add]; ring
      _ = _ := by rw [hn,pow_succ (2 : ℂ) n]; ring

theorem scaled_rawEvolution_tendsto {h : ℕ} (hardZ hardW : Fin h → ℂ)
    (parentZ parentW : ∀ k : ℕ, Fin h ⊕ Fin k) (ρ₀ : StateMatrix h)
    (hZ : Function.Injective hardZ) (hW : Function.Injective hardW) (n : ℕ) :
    Tendsto (fun u => ((2 : ℂ)^n*u^(n*(n+1))) • rawEvolution hardZ hardW parentZ parentW ρ₀ n u)
      (𝓝[≠] 0) (𝓝 (selectedEvolution parentZ parentW ρ₀ n)) := by
  simp only [← normalizedEvolution_eq_scaled]
  exact normalizedEvolution_tendsto hardZ hardW parentZ parentW ρ₀ hZ hW n

#print axioms retainedCross_scale
#print axioms normalizedEvolution_eq_scaled
#print axioms scaled_rawEvolution_tendsto
end Color.AngularCurrentLimit
