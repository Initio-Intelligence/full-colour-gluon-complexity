import GluonHardness.PhysicalDDMChains
import GluonHardness.TreeCouplingAmplitude

noncomputable section
namespace Color.PhysicalDDMDecomposition
open FourGluonSeed TreeComplexAmplitude PhysicalColorLieWords PhysicalColorWordExpansion
open PhysicalDDMChains ProjectedColorChain DDMColorContraction
open scoped Matrix

def coefficient {α} [DecidableEq α] (W : Words α) (w : List α) :=
  (W.map fun z => if z.2=w then z.1 else 0).sum

theorem regroup {α} [DecidableEq α] (W : Words α) (S : Finset (List α)) (h : ∀ z∈W,z.2∈S)
    (F : List α → ℂ) : sumWords W F=∑ w∈S,coefficient W w*F w := by
  induction W with
  | nil => simp [sumWords,coefficient]
  | cons z W ih =>
    have hs := h z (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    simp only [sumWords,List.map_cons,List.sum_cons,coefficient,add_mul,Finset.sum_add_distrib] at hh ⊢
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,hs,ite_true,hh]

theorem normalization {n} (c : Fin n → ColorIndex) (a r : Fin n) (w : List (Fin n)) :
    chainFor c a r w=(Complex.I*rootTwo)^w.length*rawChain c a r w := by
  have hm : (w.map (fun i => generator (c i))).prod=
      (Complex.I*rootTwo)^w.length • (w.map (rightGen ∘ c)).prod := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,ih,Function.comp_apply]
      rw [generator_scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']
  rw [chainFor,hm,Matrix.smul_apply,smul_eq_mul,rawChain]

def partialAmplitude {n} (p : Fin n → R4) (ε : Fin n → C4) (r a : Fin n) (w : List (Fin n)) :=
  coefficient (compiled p ε r a) w/(Complex.I*rootTwo)^w.length

theorem permutation_support {n} (p : Fin n → R4) (ε : Fin n → C4) (a r : Fin n) (har : a≠r)
    (J : List (Fin n)) (hJ : J.Nodup) (hset : J.toFinset=(Finset.univ.erase r).erase a) :
    ∀ z∈compiled p ε r a,z.2∈J.permutations' := by
  intro z hz
  obtain ⟨hn,he⟩ := word_support p ε a r har z hz
  apply List.mem_permutations'.mpr
  apply (List.perm_ext_iff_of_nodup hn hJ).mpr
  intro i
  rw [←List.mem_toFinset,←List.mem_toFinset,he,hset]

/-- The DDM chain expansion of the literal complex Feynman amplitude, for every
wave assignment. Its ordered coefficients are independent of external colors. -/
theorem physical {n} (p : Fin n → R4) (ε : Fin n → C4) (a r : Fin n) (har : a≠r)
    (J : List (Fin n)) (hJ : J.Nodup) (hset : J.toFinset=(Finset.univ.erase r).erase a)
    (g : ℂ) (c : Fin n → ColorIndex) :
    TreeCouplingAmplitude.amplitude g p ε c r=
      (J.permutations'.map fun w => g^(n-2)*chainFor c a r w*partialAmplitude p ε r a w).sum := by
  have hwords := permutation_support p ε a r har J hJ hset
  have hnodup := (List.permutations_perm_permutations' J).nodup_iff.mp (List.nodup_permutations J hJ)
  rw [TreeCouplingAmplitude.amplitude_scaling,PhysicalDDMChains.amplitude c p ε a r har,
    regroup _ J.permutations'.toFinset (fun z hz => List.mem_toFinset.mpr (hwords z hz)),Finset.mul_sum,
    ←List.sum_toFinset _ hnodup]
  apply Finset.sum_congr rfl
  intro w _
  rw [normalization,partialAmplitude]
  have h : Complex.I*rootTwo≠0 := mul_ne_zero Complex.I_ne_zero rootTwo_ne_zero
  field_simp

end Color.PhysicalDDMDecomposition
