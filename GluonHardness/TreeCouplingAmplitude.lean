import GluonHardness.TreeComplexAmplitude

/-! Literal coupling-dependent complex cubic/quartic tree recursion. Every
cubic vertex carries g and every quartic vertex carries g². -/
noncomputable section
namespace Color.TreeCouplingAmplitude
open FourGluonSeed TreeAmplitudeModel TreeComplexAmplitude
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def degree {n : Nat} (t : Tree n) : Nat := t.cubicCount+2*t.quarticCount
@[simp] theorem degree_leaf {n : Nat} (i : Fin n) : degree (.leaf i)=0 := rfl
@[simp] theorem degree_cubic {n : Nat} (t u : Tree n) : degree (.cubic t u)=degree t+degree u+1 := by
  simp only [degree,Tree.cubicCount,Tree.quarticCount]; omega
@[simp] theorem degree_quartic {n : Nat} (t u v : Tree n) :
    degree (.quartic t u v)=degree t+degree u+degree v+2 := by
  simp only [degree,Tree.cubicCount,Tree.quarticCount]; omega

theorem join2_smul (p q : R4) (B C : CCurrent) (r s : ℂ) :
    join2 p q (r•B) (s•C)=(r*s)•join2 p q B C := by
  have hl := join2_linear_left p q B 0 (s•C) r 0
  have hr := join2_linear_right p q B C 0 s 0
  simp only [zero_smul,add_zero] at hl hr
  rw [hl,hr,smul_smul]

theorem join3_smul (B C D : CCurrent) (r s t : ℂ) :
    join3 (r•B) (s•C) (t•D)=(r*s*t)•join3 B C D := by
  have h1 := join3_linear_first B 0 (s•C) (t•D) r 0
  have h2 := join3_linear_second B C 0 (t•D) s 0
  have h3 := join3_linear_third B C D 0 t 0
  simp only [zero_smul,add_zero] at h1 h2 h3
  rw [h1,h2,h3,smul_smul,smul_smul,mul_assoc]

def current {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) :
    Tree n → CCurrent
  | .leaf i => fun a=>if a=c i then ε i else 0
  | .cubic t u => ((dot (t.momentum p+u.momentum p) (t.momentum p+u.momentum p))⁻¹ : ℝ) •
      (g • join2 (t.momentum p) (u.momentum p) (current g p ε c t) (current g p ε c u))
  | .quartic t u v => ((dot (t.momentum p+u.momentum p+v.momentum p)
      (t.momentum p+u.momentum p+v.momentum p))⁻¹ : ℝ) •
      (g^2 • join3 (current g p ε c t) (current g p ε c u) (current g p ε c v))

def amputated {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) :
    Tree n → CCurrent
  | .leaf i => fun a=>if a=c i then ε i else 0
  | .cubic t u => g • join2 (t.momentum p) (u.momentum p) (current g p ε c t) (current g p ε c u)
  | .quartic t u v => g^2 • join3 (current g p ε c t) (current g p ε c u) (current g p ε c v)

theorem current_scaling {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (t : Tree n) :
    current g p ε c t=g^(degree t) • TreeComplexAmplitude.current p ε c t := by
  induction t with
  | leaf i => simp [current,TreeComplexAmplitude.current]
  | cubic t u ht hu =>
    rw [current,ht,hu,join2_smul,smul_smul,degree_cubic,TreeComplexAmplitude.current]
    rw [smul_comm]
    congr 1
    simp only [pow_add,pow_one]
    ring
  | quartic t u v ht hu hv =>
    rw [current,ht,hu,hv,join3_smul,smul_smul,degree_quartic,TreeComplexAmplitude.current]
    rw [smul_comm]
    congr 1
    simp only [pow_add]
    ring

theorem amputated_scaling {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (t : Tree n) :
    amputated g p ε c t=g^(degree t) • TreeComplexAmplitude.amputated p ε c t := by
  cases t with
  | leaf i => simp [amputated,TreeComplexAmplitude.amputated]
  | cubic t u =>
    rw [amputated,current_scaling,current_scaling,join2_smul,smul_smul,degree_cubic,TreeComplexAmplitude.amputated]
    congr 1
    simp only [pow_add,pow_one]
    ring
  | quartic t u v =>
    rw [amputated,current_scaling,current_scaling,current_scaling,join3_smul,smul_smul,degree_quartic,
      TreeComplexAmplitude.amputated]
    congr 1
    simp only [pow_add]
    ring

def totalCurrent {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) : CCurrent :=
  ∑t∈diagrams S,amputated g p ε c t

def amplitude {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (root : Fin n) : ℂ :=
  -(Complex.I^(n-3))*cdot (ε root) (totalCurrent g p ε c (Finset.univ.erase root) (c root))

theorem degree_diagram {n : Nat} (S : Finset (Fin n)) (t : Tree n) (ht : t∈diagrams S) :
    degree t=S.card-1 := by
  have h := (mem_diagrams S t).mp ht
  have hl : t.leaves.length=S.card := by rw [←h.2.2,List.toFinset_card_of_nodup h.2.1]
  have hd := t.leaves_length_eq_vertices
  unfold degree
  omega

theorem totalCurrent_scaling {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) :
    totalCurrent g p ε c S=g^(S.card-1) • TreeComplexAmplitude.totalCurrent p ε c S := by
  unfold totalCurrent TreeComplexAmplitude.totalCurrent
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [amputated_scaling,degree_diagram S t ht]

theorem amplitude_scaling {n : Nat} (g : ℂ) (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (root : Fin n) :
    amplitude g p ε c root=g^(n-2)*TreeComplexAmplitude.complexAmplitude p ε c root := by
  unfold amplitude TreeComplexAmplitude.complexAmplitude
  rw [totalCurrent_scaling]
  have hc : (Finset.univ.erase root).card-1=n-2 := by simp; omega
  rw [hc]
  simp only [Pi.smul_apply,cdot,smul_eq_mul]
  ring

/-- Full external-color and complex physical-helicity sum at real coupling g. -/
def squaredNorm {n : Nat} (g : ℝ) (p : Fin n → R4) (e : Fin n → Fin 2 → R4) (root : Fin n) : ℝ :=
  ∑a : Fin n → Fin 2,∑c : Fin n → ColorIndex,
    Complex.normSq (amplitude (g : ℂ) p
      (fun i=>PhysicalPolarizationCompleteness.helicityVector (e i) (a i)) c root)

theorem squaredNorm_scaling {n : Nat} (g : ℝ) (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (root : Fin n) :
    squaredNorm g p e root=g^(2*(n-2))*TreeInclusiveObservable.squaredNorm p e root := by
  unfold squaredNorm
  simp_rw [amplitude_scaling,map_mul,map_pow]
  have hp : (Complex.normSq (g : ℂ))^(n-2)=g^(2*(n-2)) := by
    simp [Complex.normSq_apply,pow_mul,pow_two]
  rw [hp]
  simp_rw [←Finset.mul_sum]
  rw [complex_helicity_squaredNorm]

@[simp] theorem amplitude_one {n : Nat} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (root : Fin n) :
    amplitude 1 p ε c root=TreeComplexAmplitude.complexAmplitude p ε c root := by
  simp [amplitude_scaling]

@[simp] theorem squaredNorm_one {n : Nat} (p : Fin n → R4) (e : Fin n → Fin 2 → R4) (root : Fin n) :
    squaredNorm 1 p e root=TreeInclusiveObservable.squaredNorm p e root := by
  simp [squaredNorm_scaling]

theorem squaredNorm_factor_pos {n : Nat} (g : ℝ) (hg : g≠0) : 0<g^(2*(n-2)) := by
  rw [pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hg) _

#print axioms squaredNorm_scaling

#print axioms current_scaling
#print axioms amplitude_scaling
end Color.TreeCouplingAmplitude
