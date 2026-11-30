import GluonHardness.TreeHelicityTransform
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Literal complex Lorentz/color tree recursion and its coefficient expansion. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace Color.TreeComplexAmplitude
open FourGluonSeed TreeAmplitudeModel TreePartitions
open scoped BigOperators
abbrev C4 := Fin 4 → ℂ
abbrev CCurrent := ColorIndex → C4

def lift (B : R4) : C4 := fun μ => (B μ : ℂ)
def cdot (B C : C4) : ℂ := B 0*C 0-B 1*C 1-B 2*C 2-B 3*C 3

def cubic (p q : R4) (B C : C4) : C4 := fun μ =>
  cdot B C * ((p μ-q μ : ℝ) : ℂ) +
  cdot B (lift (q-(-(p+q)))) * C μ + cdot C (lift ((-(p+q))-p)) * B μ

def vertexTwo (a b c : ColorIndex) (p q : R4) (B C : C4) : C4 :=
  (structureConstant b c a : ℂ) • cubic p q B C

def vertexThree (a b c d : ColorIndex) (B C D : C4) : C4 := fun μ =>
  ∑ e : ColorIndex,
    (((structureConstant a b e * structureConstant c d e : ℝ) : ℂ) *
      (C μ * cdot B D - D μ * cdot B C) +
    ((structureConstant a c e * structureConstant b d e : ℝ) : ℂ) *
      (B μ * cdot C D - D μ * cdot B C) +
    ((structureConstant a d e * structureConstant b c e : ℝ) : ℂ) *
      (B μ * cdot C D - C μ * cdot B D))

def join2 (p q : R4) (B C : CCurrent) : CCurrent := fun a =>
  ∑ b, ∑ c, vertexTwo a b c p q (B b) (C c)
def join3 (B C D : CCurrent) : CCurrent := fun a =>
  ∑ b, ∑ c, ∑ d, vertexThree a b c d (B b) (C c) (D d)

def current {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) :
    Tree n → CCurrent
  | .leaf i => fun a => if a=c i then ε i else 0
  | .cubic t u => ((dot (t.momentum p+u.momentum p) (t.momentum p+u.momentum p))⁻¹ : ℝ) •
      join2 (t.momentum p) (u.momentum p) (current p ε c t) (current p ε c u)
  | .quartic t u v =>
      ((dot (t.momentum p+u.momentum p+v.momentum p)
        (t.momentum p+u.momentum p+v.momentum p))⁻¹ : ℝ) •
      join3 (current p ε c t) (current p ε c u) (current p ε c v)

def amputated {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex) :
    Tree n → CCurrent
  | .leaf i => fun a => if a=c i then ε i else 0
  | .cubic t u => join2 (t.momentum p) (u.momentum p) (current p ε c t) (current p ε c u)
  | .quartic t u v => join3 (current p ε c t) (current p ε c u) (current p ε c v)

def totalCurrent {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4) (c : Fin n → ColorIndex)
    (S : Finset (Fin n)) : CCurrent := ∑ t ∈ diagrams S, amputated p ε c t

def complexAmplitude {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (root : Fin n) : ℂ :=
  -(Complex.I^(n-3))*cdot (ε root) (totalCurrent p ε c (Finset.univ.erase root) (c root))

theorem cdot_lift (B C : R4) : cdot (lift B) (lift C) = (dot B C : ℂ) := by
  simp [cdot,lift,dot]

theorem vertexTwo_lift (a b c : ColorIndex) (p q B C : R4) :
    vertexTwo a b c p q (lift B) (lift C) = lift (cubicVertex a b c p q B C) := by
  ext μ
  simp [vertexTwo,cubic,cubicVertex,cubicCurrent,cdot_lift,lift]

theorem vertexThree_lift (a b c d : ColorIndex) (B C D : R4) :
    vertexThree a b c d (lift B) (lift C) (lift D) = lift (quarticVertex a b c d B C D) := by
  ext μ
  simp [vertexThree,quarticVertex,cdot_lift,lift]

theorem join2_lift (p q : R4) (B C : Current) :
    join2 p q (fun a => lift (B a)) (fun a => lift (C a)) = fun a => lift (joinTwo p q B C a) := by
  ext a μ
  simp only [join2,joinTwo,vertexTwo_lift,Finset.sum_apply,lift,Complex.ofReal_sum]

theorem join3_lift (B C D : Current) :
    join3 (fun a => lift (B a)) (fun a => lift (C a)) (fun a => lift (D a)) =
      fun a => lift (joinThree B C D a) := by
  ext a μ
  simp only [join3,joinThree,vertexThree_lift,Finset.sum_apply,lift,Complex.ofReal_sum]

theorem current_lift {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (T : Tree n) :
    current p (fun i => lift (ε i)) c T = fun a => lift (T.current p ε c a) := by
  induction T with
  | leaf i => ext a μ; simp [current,Tree.current,lift]; split_ifs <;> rfl
  | cubic T U hT hU =>
    rw [current,hT,hU,join2_lift]
    ext a μ
    simp [Tree.current,lift,Complex.real_smul]
  | quartic T U V hT hU hV =>
    rw [current,hT,hU,hV,join3_lift]
    ext a μ
    simp [Tree.current,lift,Complex.real_smul]

theorem amputated_lift {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (T : Tree n) :
    amputated p (fun i => lift (ε i)) c T = fun a => lift (T.amputated p ε c a) := by
  cases T with
  | leaf i => ext a μ; simp [amputated,Tree.amputated,lift]; split_ifs <;> rfl
  | cubic T U => simpa only [amputated,Tree.amputated,current_lift] using join2_lift _ _ _ _
  | quartic T U V => simpa only [amputated,Tree.amputated,current_lift] using join3_lift _ _ _

theorem complexAmplitude_lift {n : ℕ} (p ε : Fin n → R4) (c : Fin n → ColorIndex)
    (root : Fin n) : complexAmplitude p (fun i => lift (ε i)) c root = amplitude p ε c root := by
  have he : totalCurrent p (fun i => lift (ε i)) c (Finset.univ.erase root) =
      fun a => lift (amputatedCurrent p ε c (Finset.univ.erase root) a) := by
    ext a μ
    simp only [totalCurrent,amputatedCurrent,amputated_lift,Finset.sum_apply,lift,Complex.ofReal_sum]
  rw [complexAmplitude,he,cdot_lift]
  rfl

theorem vertexTwo_linear_left (a b c : ColorIndex) (p q : R4) (B C D : C4) (r s : ℂ) :
    vertexTwo a b c p q (r • B+s • C) D =
      r • vertexTwo a b c p q B D+s • vertexTwo a b c p q C D := by
  ext μ
  simp only [vertexTwo,cubic,cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem vertexTwo_linear_right (a b c : ColorIndex) (p q : R4) (B C D : C4) (r s : ℂ) :
    vertexTwo a b c p q B (r • C+s • D) =
      r • vertexTwo a b c p q B C+s • vertexTwo a b c p q B D := by
  ext μ
  simp only [vertexTwo,cubic,cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem vertexThree_linear_first (a b c d : ColorIndex) (B C D E : C4) (r s : ℂ) :
    vertexThree a b c d (r • B+s • C) D E =
      r • vertexThree a b c d B D E+s • vertexThree a b c d C D E := by
  ext μ
  simp only [vertexThree,cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem vertexThree_linear_second (a b c d : ColorIndex) (B C D E : C4) (r s : ℂ) :
    vertexThree a b c d B (r • C+s • D) E =
      r • vertexThree a b c d B C E+s • vertexThree a b c d B D E := by
  ext μ
  simp only [vertexThree,cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem vertexThree_linear_third (a b c d : ColorIndex) (B C D E : C4) (r s : ℂ) :
    vertexThree a b c d B C (r • D+s • E) =
      r • vertexThree a b c d B C D+s • vertexThree a b c d B C E := by
  ext μ
  simp only [vertexThree,cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem join2_linear_left (p q : R4) (B C D : CCurrent) (r s : ℂ) :
    join2 p q (r • B+s • C) D = r • join2 p q B D+s • join2 p q C D := by
  ext a μ
  simp only [join2,Pi.add_apply,Pi.smul_apply,vertexTwo_linear_left,Finset.sum_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem join2_linear_right (p q : R4) (B C D : CCurrent) (r s : ℂ) :
    join2 p q B (r • C+s • D) = r • join2 p q B C+s • join2 p q B D := by
  ext a μ
  simp only [join2,Pi.add_apply,Pi.smul_apply,vertexTwo_linear_right,Finset.sum_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem join3_linear_first (B C D E : CCurrent) (r s : ℂ) :
    join3 (r • B+s • C) D E = r • join3 B D E+s • join3 C D E := by
  ext a μ
  simp only [join3,Pi.add_apply,Pi.smul_apply,vertexThree_linear_first,Finset.sum_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem join3_linear_second (B C D E : CCurrent) (r s : ℂ) :
    join3 B (r • C+s • D) E = r • join3 B C E+s • join3 B D E := by
  ext a μ
  simp only [join3,Pi.add_apply,Pi.smul_apply,vertexThree_linear_second,Finset.sum_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem join3_linear_third (B C D E : CCurrent) (r s : ℂ) :
    join3 B C (r • D+s • E) = r • join3 B C D+s • join3 B C E := by
  ext a μ
  simp only [join3,Pi.add_apply,Pi.smul_apply,vertexThree_linear_third,Finset.sum_apply,
    smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem current_congr {n : ℕ} (p : Fin n → R4) (ε η : Fin n → C4)
    (c : Fin n → ColorIndex) (T : Tree n) (h : ∀ i ∈ T.leaves, ε i=η i) :
    current p ε c T = current p η c T := by
  induction T with
  | leaf i => simp only [current,h i (by simp [Tree.leaves])]
  | cubic T U hT hU =>
    simp only [current,hT (fun i hi => h i (by simp [Tree.leaves,hi])),
      hU (fun i hi => h i (by simp [Tree.leaves,hi]))]
  | quartic T U V hT hU hV =>
    simp only [current,hT (fun i hi => h i (by simp [Tree.leaves,hi])),
      hU (fun i hi => h i (by simp [Tree.leaves,hi])),
      hV (fun i hi => h i (by simp [Tree.leaves,hi]))]

theorem current_update_outside {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (T : Tree n) (i : Fin n) (hi : i ∉ T.leaves) (B : C4) :
    current p (Function.update ε i B) c T = current p ε c T := by
  apply current_congr
  intro j hj
  exact Function.update_of_ne (by intro h; subst j; exact hi hj) _ _

def propagator {n : ℕ} (p : Fin n → R4) : Tree n → ℝ
  | .leaf _ => 1
  | .cubic T U => (dot (T.momentum p+U.momentum p) (T.momentum p+U.momentum p))⁻¹
  | .quartic T U V => (dot (T.momentum p+U.momentum p+V.momentum p)
      (T.momentum p+U.momentum p+V.momentum p))⁻¹

theorem current_eq_propagator {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (T : Tree n) :
    current p ε c T = propagator p T • amputated p ε c T := by
  cases T <;> simp only [current,propagator,amputated,one_smul]

theorem current_amputated_linear {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (T : Tree n) (hN : T.leaves.Nodup)
    (i : Fin n) (hi : i ∈ T.leaves) (B C : C4) (r s : ℂ) :
    current p (Function.update ε i (r • B+s • C)) c T =
      r • current p (Function.update ε i B) c T+s • current p (Function.update ε i C) c T ∧
    amputated p (Function.update ε i (r • B+s • C)) c T =
      r • amputated p (Function.update ε i B) c T+s • amputated p (Function.update ε i C) c T := by
  induction T with
  | leaf j =>
    have hij : i=j := by simpa [Tree.leaves] using hi
    subst j
    constructor <;> ext a μ <;>
      simp only [current,amputated,Function.update_self,Pi.add_apply,Pi.smul_apply] <;>
      split_ifs <;> simp
  | cubic T U hT hU =>
    have hn := List.nodup_append.mp hN
    have ha : amputated p (Function.update ε i (r • B+s • C)) c (.cubic T U) =
        r • amputated p (Function.update ε i B) c (.cubic T U)+
        s • amputated p (Function.update ε i C) c (.cubic T U) := by
      rcases List.mem_append.mp hi with hi | hi
      · have hu : i ∉ U.leaves := fun hu => hn.2.2 i hi i hu rfl
        simp only [amputated,current_update_outside p ε c U i hu,
          (hT hn.1 hi).1,join2_linear_left]
      · have ht : i ∉ T.leaves := fun ht => hn.2.2 i ht i hi rfl
        simp only [amputated,current_update_outside p ε c T i ht,
          (hU hn.2.1 hi).1,join2_linear_right]
    refine ⟨?_,ha⟩
    simp only [current_eq_propagator,ha,smul_add,smul_comm (propagator p (.cubic T U))]
  | quartic T U V hT hU hV =>
    have hn := List.nodup_append.mp hN
    have htu := List.nodup_append.mp hn.1
    have ha : amputated p (Function.update ε i (r • B+s • C)) c (.quartic T U V) =
        r • amputated p (Function.update ε i B) c (.quartic T U V)+
        s • amputated p (Function.update ε i C) c (.quartic T U V) := by
      rcases List.mem_append.mp hi with hi | hi
      · have hv : i ∉ V.leaves := fun hv => hn.2.2 i hi i hv rfl
        rcases List.mem_append.mp hi with hi | hi
        · have hu : i ∉ U.leaves := fun hu => htu.2.2 i hi i hu rfl
          simp only [amputated,current_update_outside p ε c U i hu,
            current_update_outside p ε c V i hv,(hT htu.1 hi).1,join3_linear_first]
        · have ht : i ∉ T.leaves := fun ht => htu.2.2 i ht i hi rfl
          simp only [amputated,current_update_outside p ε c T i ht,
            current_update_outside p ε c V i hv,(hU htu.2.1 hi).1,join3_linear_second]
      · have ht : i ∉ T.leaves := fun ht => hn.2.2 i
          (List.mem_append_left _ ht) i hi rfl
        have hu : i ∉ U.leaves := fun hu => hn.2.2 i
          (List.mem_append_right _ hu) i hi rfl
        simp only [amputated,current_update_outside p ε c T i ht,
          current_update_outside p ε c U i hu,(hV hn.2.1 hi).1,join3_linear_third]
    refine ⟨?_,ha⟩
    simp only [current_eq_propagator,ha,smul_add,smul_comm (propagator p (.quartic T U V))]

theorem amputated_congr {n : ℕ} (p : Fin n → R4) (ε η : Fin n → C4)
    (c : Fin n → ColorIndex) (T : Tree n) (h : ∀ i ∈ T.leaves, ε i=η i) :
    amputated p ε c T = amputated p η c T := by
  cases T with
  | leaf i => simp only [amputated,h i (by simp [Tree.leaves])]
  | cubic T U =>
    simp only [amputated,current_congr p ε η c T (fun i hi => h i (by simp [Tree.leaves,hi])),
      current_congr p ε η c U (fun i hi => h i (by simp [Tree.leaves,hi]))]
  | quartic T U V =>
    simp only [amputated,current_congr p ε η c T (fun i hi => h i (by simp [Tree.leaves,hi])),
      current_congr p ε η c U (fun i hi => h i (by simp [Tree.leaves,hi])),
      current_congr p ε η c V (fun i hi => h i (by simp [Tree.leaves,hi]))]

theorem totalCurrent_update_outside {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (B : C4) :
    totalCurrent p (Function.update ε i B) c S = totalCurrent p ε c S := by
  apply Finset.sum_congr rfl
  intro T hT
  apply amputated_congr
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    exact hi (by rw [← ((mem_diagrams S T).mp hT).2.2]; exact List.mem_toFinset.mpr hj)
  exact Function.update_of_ne hji _ _

theorem totalCurrent_linear {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (B C : C4) (r s : ℂ) :
    totalCurrent p (Function.update ε i (r • B+s • C)) c S =
      r • totalCurrent p (Function.update ε i B) c S+s • totalCurrent p (Function.update ε i C) c S := by
  unfold totalCurrent
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hn := (mem_diagrams S T).mp hT
  exact (current_amputated_linear p ε c T hn.2.1 i
    (List.mem_toFinset.mp (hn.2.2 ▸ hi)) B C r s).2

theorem cdot_linear_left (B C D : C4) (r s : ℂ) :
    cdot (r • B+s • C) D = r*cdot B D+s*cdot C D := by
  simp only [cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cdot_linear_right (B C D : C4) (r s : ℂ) :
    cdot B (r • C+s • D) = r*cdot B C+s*cdot B D := by
  simp only [cdot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem complexAmplitude_linear {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4)
    (c : Fin n → ColorIndex) (root i : Fin n) (B C : C4) (r s : ℂ) :
    complexAmplitude p (Function.update ε i (r • B+s • C)) c root =
      r*complexAmplitude p (Function.update ε i B) c root+
      s*complexAmplitude p (Function.update ε i C) c root := by
  by_cases hi : i=root
  · subst i
    simp only [complexAmplitude,Function.update_self,
      totalCurrent_update_outside p ε c (Finset.univ.erase root) root (Finset.notMem_erase _ _),
      cdot_linear_left]
    ring
  · have hm : i ∈ Finset.univ.erase root := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
    simp only [complexAmplitude,Function.update_of_ne (Ne.symm hi),
      totalCurrent_linear p ε c _ i hm,Pi.add_apply,Pi.smul_apply,cdot_linear_right]
    ring

/-- Multilinearity is derived from the actual recursion and duplicate-free diagram
leaves; it is not an assumption about the complex amplitude. -/
def amplitudeMultilinear {n : ℕ} (p : Fin n → R4) (c : Fin n → ColorIndex) (root : Fin n) :
    MultilinearMap ℂ (fun _ : Fin n => C4) ℂ :=
  MultilinearMap.mk' (fun ε => complexAmplitude p ε c root)
    (by intro ε i B C; simpa using complexAmplitude_linear p ε c root i B C 1 1)
    (by intro ε i r B; simpa using complexAmplitude_linear p ε c root i B 0 r 0)

theorem complexAmplitude_expansion {n : ℕ} (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (Z : Fin n → Fin 2 → ℂ)
    (c : Fin n → ColorIndex) (root : Fin n) :
    complexAmplitude p (fun i => ∑ b, Z i b • lift (e i b)) c root =
      TreeHelicityTransform.coefficientAmplitude p e Z c root := by
  have h := (amplitudeMultilinear p c root).map_sum (fun i b => Z i b • lift (e i b))
  simp_rw [MultilinearMap.map_smul_univ] at h
  simpa only [amplitudeMultilinear,MultilinearMap.mk',MultilinearMap.coe_mk,smul_eq_mul,complexAmplitude_lift,
    TreeHelicityTransform.coefficientAmplitude] using h

theorem helicityVector_expansion (e : Fin 2 → R4) (a : Fin 2) :
    PhysicalPolarizationCompleteness.helicityVector e a =
      ∑ b, TreeHelicityTransform.coefficient a b • lift (e b) := by
  ext μ
  fin_cases a <;>
    simp [PhysicalPolarizationCompleteness.helicityVector,PhysicalPolarizationCompleteness.helicity,
      TreeHelicityTransform.coefficient,Fin.sum_univ_succ,lift] <;> ring

theorem complexAmplitude_helicity {n : ℕ} (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (a : Fin n → Fin 2) (c : Fin n → ColorIndex) (root : Fin n) :
    complexAmplitude p (fun i => PhysicalPolarizationCompleteness.helicityVector (e i) (a i)) c root =
      TreeHelicityTransform.helicityAmplitude p e a c root := by
  simp_rw [helicityVector_expansion]
  exact complexAmplitude_expansion p e (fun i => TreeHelicityTransform.coefficient (a i)) c root

theorem complex_helicity_squaredNorm {n : ℕ} (p : Fin n → R4)
    (e : Fin n → Fin 2 → R4) (root : Fin n) :
    (∑ a : Fin n → Fin 2, ∑ c : Fin n → ColorIndex,
      Complex.normSq (complexAmplitude p
        (fun i => PhysicalPolarizationCompleteness.helicityVector (e i) (a i)) c root)) =
      TreeInclusiveObservable.squaredNorm p e root := by
  simp_rw [complexAmplitude_helicity]
  exact TreeHelicityTransform.helicity_squaredNorm p e root

#print axioms complexAmplitude_lift
#print axioms current_amputated_linear
#print axioms complexAmplitude_linear
#print axioms complexAmplitude_expansion
#print axioms complexAmplitude_helicity
#print axioms complex_helicity_squaredNorm
end Color.TreeComplexAmplitude
