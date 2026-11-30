import GluonHardness.MatrixUnitCycleKernel
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Lagrange

/-! Removal of the diagonal regulator by a polynomial with the stated
off-diagonal degree, over any field, including rational and Gaussian inputs. -/
noncomputable section
namespace CycleRegulatorPolynomial
open Equiv Finset Polynomial MatrixUnitCycleKernel
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Field K]

def edges (p : Perm ι) := univ.image (fun i => (i,p i))

private theorem injective_edge (p : Perm ι) : Function.Injective (fun i => (i,p i)) :=
  fun _ _ h => congrArg Prod.fst h

theorem off_diagonal [Nontrivial ι] {p : Perm ι} (hp : p.IsCycleOn Set.univ) :
    edges p ⊆ univ.offDiag := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(hp.apply_ne Set.nontrivial_univ (Set.mem_univ i)).symm⟩

def factor (z : ι → K) (e : ι×ι) : K[X] := C (z e.1-z e.2)-X
def denominator (z : ι → K) := ∏ e ∈ univ.offDiag, factor z e

def residual (z : ι → K) (p : Perm ι) := ∏ e ∈ univ.offDiag \ edges p, factor z e

def numerator (a b : ι → κ) (z : ι → K) : K[X] := by
  classical
  exact ∑ p : Perm ι, if p.IsCycleOn Set.univ ∧ ∀ i,b i=a (p i) then residual z p else 0

theorem residual_degree [Nontrivial ι] (z : ι → K) {p : Perm ι} (hp : p.IsCycleOn Set.univ) :
    (residual z p).natDegree ≤ Fintype.card ι*(Fintype.card ι-1)-Fintype.card ι := by
  have hc : (edges p).card=Fintype.card ι := by rw [edges,card_image_of_injective _ (injective_edge p),card_univ]
  calc
    _ ≤ ∑ e ∈ univ.offDiag \ edges p, (factor z e).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _e ∈ univ.offDiag \ edges p, 1 := Finset.sum_le_sum (fun e _ => by
      simpa [factor] using (natDegree_sub_le (C (z e.1-z e.2)) (X : K[X])) )
    _ = _ := by simp [card_sdiff_of_subset (off_diagonal hp),offDiag_card,hc,Nat.mul_sub]

theorem numerator_degree [Nontrivial ι] (a b : ι → κ) (z : ι → K) :
    (numerator a b z).natDegree ≤ Fintype.card ι*(Fintype.card ι-1)-Fintype.card ι := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro p _
  split
  next h => exact residual_degree z h.1
  next _ => simp

theorem denominator_nonzero (z : ι → K) (d : K) (h : ∀ i j,i≠j → z i-z j≠d) :
    (denominator z).eval d ≠ 0 := by
  simp only [denominator,eval_prod,factor,eval_sub,eval_C,eval_X]
  exact Finset.prod_ne_zero_iff.mpr (fun e he => sub_ne_zero.mpr (h _ _ (mem_offDiag.mp he).2.2))

theorem clears [Nontrivial ι] (a b : ι → κ) (z : ι → K) (d : K)
    (h : ∀ i j,i≠j → z i-z j≠d) :
    (numerator a b z).eval d=(denominator z).eval d * hamiltonian (regulated a b z d) := by
  classical
  simp only [numerator,eval_finsetSum,hamiltonian,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.IsCycleOn Set.univ
  · by_cases hm : ∀ i,b i=a (p i)
    · rw [if_pos ⟨hp,hm⟩,if_pos hp]
      simp only [regulated,masked,hm,ite_true]
      have hi : (∏ i,(z i-z (p i)-d)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
        sub_ne_zero.mpr (h _ _ (hp.apply_ne Set.nontrivial_univ (Set.mem_univ i)).symm))
      have factorize := Finset.prod_sdiff (f := fun e : ι×ι => z e.1-z e.2-d) (off_diagonal hp)
      rw [edges,Finset.prod_image (injective_edge p).injOn] at factorize
      simp only [residual,denominator,eval_prod,factor,eval_sub,eval_C,eval_X,← Finset.prod_inv_distrib]
      rw [←factorize]
      simp [edges,hi,mul_assoc]
    · obtain ⟨i,hi⟩ := not_forall.mp hm
      have hz : ∏ j,regulated a b z d j (p j)=0 :=
        Finset.prod_eq_zero (mem_univ i) (by simp [regulated,masked,hi])
      simp [hp,hm,hz]
  · simp [hp]

theorem value_at_zero [Nontrivial ι] (a b : ι → κ) (z : ι → K) (hz : Function.Injective z) :
    hamiltonian (regulated a b z 0)=(numerator a b z).eval 0/(denominator z).eval 0 := by
  have h : ∀ i j,i≠j → z i-z j≠0 := fun i j hij => sub_ne_zero.mpr (hz.ne hij)
  rw [clears a b z 0 h]
  exact (mul_div_cancel_left₀ _ (denominator_nonzero z 0 h)).symm

def degreeBound (ι : Type*) [Fintype ι] := Fintype.card ι*(Fintype.card ι-1)-Fintype.card ι
def candidateCount (ι : Type*) [Fintype ι] := (Fintype.card ι)^2 + degreeBound ι + 1

def nodes [DecidableEq K] (z : ι → K) : Finset ℕ :=
  (range (candidateCount ι)).filter (fun t => ∀ i j,z i-z j≠((t+1:ℕ):K))

theorem enough_nodes [DecidableEq K] [CharZero K] (z : ι → K) :
    degreeBound ι < (nodes z).card := by
  classical
  let pool := range (candidateCount ι)
  let bad := pool \ nodes z
  let emb : ℕ → K := fun t => ((t+1 : ℕ) : K)
  have hinj : Function.Injective emb := by intro x y h; dsimp [emb] at h; exact Nat.succ_injective (Nat.cast_injective h)
  have subset : bad.image emb ⊆ (univ : Finset (ι×ι)).image (fun e => z e.1-z e.2) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    have h : ¬ ∀ i j,z i-z j≠emb t := by
      intro hv
      apply hn
      exact mem_filter.mpr ⟨ht,hv⟩
    push Not at h
    obtain ⟨i,j,hij⟩ := h
    exact mem_image.mpr ⟨(i,j),mem_univ _,hij⟩
  have bound := (card_le_card subset).trans (card_image_le)
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_prod,←pow_two] at bound
  have sub : nodes z ⊆ pool := filter_subset ..
  have hcard : bad.card=pool.card-(nodes z).card := card_sdiff_of_subset sub
  simp only [pool,card_range,candidateCount] at hcard
  omega

theorem interpolate_zero [Nontrivial ι] [DecidableEq K] [CharZero K] (a b : ι → κ)
    (z : ι → K) (hz : Function.Injective z) :
    hamiltonian (regulated a b z 0) =
      (Lagrange.interpolate (nodes z) (fun t => ((t+1:ℕ):K))
        (fun t => (denominator z).eval ((t+1:ℕ):K)*hamiltonian (regulated a b z ((t+1:ℕ):K)))).eval 0 /
        (denominator z).eval 0 := by
  have hi : Function.Injective (fun t : ℕ => ((t+1:ℕ):K)) := by
    intro x y h; exact Nat.succ_injective (Nat.cast_injective h)
  have hd := (numerator_degree a b z).trans_lt (enough_nodes z)
  rw [value_at_zero a b z hz]
  congr 2
  apply Lagrange.eq_interpolate_of_eval_eq _ hi.injOn
  · exact (degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hd)
  · intro t ht
    exact clears a b z _ (fun i j _ => (mem_filter.mp ht).2 i j)

theorem node_avoids [DecidableEq K] (z : ι → K) {t : ℕ} (ht : t∈nodes z) (i j : ι) :
    z i-z j≠((t+1:ℕ):K) := (mem_filter.mp ht).2 i j

theorem node_count_le [DecidableEq K] (z : ι → K) : (nodes z).card ≤ candidateCount ι :=
  (Finset.card_le_card (Finset.filter_subset ..)).trans (le_of_eq (Finset.card_range _))

end CycleRegulatorPolynomial
