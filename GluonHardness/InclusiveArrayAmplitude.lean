import GluonHardness.PhysicalRankArray
import GluonHardness.TreeComplexAmplitude

/-! Amputated root contraction for a shared bank of currents, followed by the
literal sum over 16 external states per leg. -/
noncomputable section
namespace Color.InclusiveArrayAmplitude
open FourGluonSeed TreeAmplitudeModel TreePartitions PhysicalRankArray
open SeparableTreeVertices RankArrayProgram ColoredArrayConvolution
open ColoredTransformTable ColoredRankedConvolution
variable {n q : ℕ}

def rootWord (r : Fin n) (a : Fin n → Fin q) : Word q n :=
  fun i => if i=r then none else some (a i)

theorem support_root (r : Fin n) (a : Fin n → Fin q) :
    support (rootWord r a) = Finset.univ.erase r := by
  ext i
  by_cases h : i=r <;> simp [support,rootWord,h]

def sharedBank (d : Legs q n) := amputate (data d) (n-3)

def contract (d : Legs q n) (bank : Bank (Table ℝ q n)) (r : Fin n)
    (a : Fin n → Fin q) : ℂ :=
  let x := rootWord r a
  let ε := d.wave r (some (a r))
  let color := d.color r (some (a r))
  (-(Complex.I^(n-3))) * (dot ε (fun μ => read n (get bank (color,μ)) x) : ℂ)

theorem entry_exact (d : Legs q n) (hn : 3≤n) (r : Fin n) (a : Fin n → Fin q) :
    contract d (sharedBank d).result r a =
      amplitude d.p (fun i => d.wave i (some (a i))) (fun i => d.color i (some (a i))) r := by
  let x := rootWord r a
  let S : Finset (Fin n) := Finset.univ.erase r
  have hs : support x=S := support_root r a
  have hc : (support x).card=n-1 := by simp [hs,S,Finset.card_erase_of_mem]
  have hε (i : Fin n) (hi : i∈S) : pol d x i = d.wave i (some (a i)) := by
    have h : i≠r := (Finset.mem_erase.mp hi).1
    simp [pol,x,rootWord,h]
  have hc' (i : Fin n) (hi : i∈S) : col d x i = d.color i (some (a i)) := by
    have h : i≠r := (Finset.mem_erase.mp hi).1
    simp [col,x,rootWord,h]
  have ha := (TreeGaugeShift.amputatedCurrent_congr d.p _ _ (col d x) S hε).trans
    (TreeCurrentSupport.amputatedCurrent_congr_colors d.p _ _ _ S hc')
  have eqv (o : Component) := root_exact d x o (by omega)
  rw [show (support x).card-2=n-3 by omega,hs,ha] at eqv
  let color := d.color r (some (a r))
  have hv : (fun μ => read n (get (sharedBank d).result (color,μ)) x) =
      amputatedCurrent d.p (fun i => d.wave i (some (a i))) (fun i => d.color i (some (a i))) S color :=
    funext fun μ => eqv (color,μ)
  exact congrArg (fun v : R4 => -(Complex.I^(n-3)) * (dot (d.wave r (some (a r))) v : ℂ)) hv

/-- One fixed bijection records the real transverse label and external adjoint color. -/
def state : Fin 16 ≃ Fin 2 × ColorIndex := (@finProdFinEquiv 2 8).symm

def legs (p : Fin n → R4) (ε : Fin n → Fin 2 → R4) : Legs 16 n where
  p := p
  wave i j := ε i (state (j.getD 0)).1
  color _ j := (state (j.getD 0)).2

def colorSpin : (Fin n → Fin 16) ≃ (Fin n → Fin 2) × (Fin n → ColorIndex) :=
  (Equiv.piCongrRight fun _ => state).trans (Equiv.arrowProdEquivProdArrow ..)

def inclusive (p : Fin n → R4) (ε : Fin n → Fin 2 → R4) (r : Fin n) : ℝ :=
  let d := legs p ε
  let b := (sharedBank d).result
  ∑ a : Fin n → Fin 16, Complex.normSq (contract d b r a)

theorem real_inclusive (p : Fin n → R4) (ε : Fin n → Fin 2 → R4) (hn : 3≤n) (r : Fin n) :
    inclusive p ε r = TreeInclusiveObservable.squaredNorm p ε r := by
  unfold inclusive TreeInclusiveObservable.squaredNorm
  simp_rw [entry_exact _ hn]
  let f := fun a : (Fin n → Fin 2) × (Fin n → ColorIndex) =>
    Complex.normSq (amplitude p (fun i => ε i (a.1 i)) a.2 r)
  exact (colorSpin.sum_comp f).trans (Fintype.sum_prod_type f)

theorem helicity_inclusive (p : Fin n → R4) (ε : Fin n → Fin 2 → R4) (hn : 3≤n) (r : Fin n) :
    inclusive p ε r = ∑ a : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
      Complex.normSq (TreeComplexAmplitude.complexAmplitude p
        (fun i => PhysicalPolarizationCompleteness.helicityVector (ε i) (a i)) c r) :=
  (real_inclusive p ε hn r).trans (TreeComplexAmplitude.complex_helicity_squaredNorm p ε r).symm

theorem shared_operations (d : Legs q n) :
    (sharedBank d).operations ≤ ((n-1)+1)^3 * (4*32*426004*(q+1)) * (q+1)^(n-1) := by
  have := amputate_operations (data d) (n-3)
  cases n with
  | zero => simp [sharedBank,amputate_operations] at *; omega
  | succ m =>
    simp only [Nat.succ_sub_one]
    change (amputate _ _).operations ≤ _
    apply this.trans
    have h : m+1-3+1≤m+1 := by omega
    rw [pow_succ (q+1) m]
    calc
      _ ≤ (m+1)*(32*426004*((m+1+1)^2*((q+1)^m*(q+1)))) := by gcongr
      _ ≤ (m+1)*(32*426004*((2*(m+1))^2*((q+1)^m*(q+1)))) := by gcongr; omega
      _ = _ := by ring

end Color.InclusiveArrayAmplitude
