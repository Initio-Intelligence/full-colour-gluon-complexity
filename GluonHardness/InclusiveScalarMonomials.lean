import GluonHardness.TreeScalarMonomials
import GluonHardness.TreeInclusiveObservable

noncomputable section
namespace Color.InclusiveScalarMonomials
open TreeAmplitudeModel TreePartitions FourGluonSeed TreeScalarMonomials SeparableTreeVertices

abbrev Term {n} (root : Fin n) :=
  Σ d : Diagram (Finset.univ.erase root),Fin 4 × Assignment d.val

def signedWave (w : R4) (μ : Fin 4) := if μ=0 then w μ else -w μ

theorem dot_eq (w x : R4) : dot w x=∑ μ,signedWave w μ*x μ := by
  simp [dot,signedWave,Fin.sum_univ_four]; ring

def term {n} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (root : Fin n) (j : Term root) :=
  signedWave (ε root) j.2.1 * weight p ε c j.1.val true (c root,j.2.1) j.2.2

theorem dot_expansion {n} (p ε : Fin n → R4) (c : Fin n → ColorIndex) (root : Fin n) :
    (∑ j : Term root,term p ε c root j)=
      dot (ε root) (amputatedCurrent p ε c (Finset.univ.erase root) (c root)) := by
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,term,←Finset.mul_sum,expansion,Bool.true_eq,ite_true,coord]
  simp only [←dot_eq]
  unfold amputatedCurrent
  rw [←dot_sum_right]
  simp only [Finset.sum_apply]
  congr 1
  exact Finset.sum_coe_sort (diagrams (Finset.univ.erase root)) (fun t => t.amputated p ε c (c root))

abbrev Index {n} (r : Fin n) := (Fin n → Fin 2) × (Fin n → ColorIndex) × Term r × Term r

def contribution {n} (p : Fin n → R4) (E : Fin n → Fin 2 → R4) (r : Fin n) (j : Index r) :=
  let ε i := E i (j.1 i)
  term p ε j.2.1 r j.2.2.1 * term p ε j.2.1 r j.2.2.2

theorem inclusive {n} (p : Fin n → R4) (E : Fin n → Fin 2 → R4) (r : Fin n) :
    TreeInclusiveObservable.squaredNorm p E r=∑ j : Index r,contribution p E r j := by
  unfold TreeInclusiveObservable.squaredNorm
  simp only [Fintype.sum_prod_type,contribution]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro c _
  rw [←Finset.sum_mul_sum,dot_expansion]
  simp [amplitude,Complex.normSq_mul,map_pow,pow_two]

theorem term_count {n} (r : Fin n) :
    Fintype.card (Term r)≤(n+3)^(2*n)*(4*32^(2*n)) := by
  classical
  let S := Finset.univ.erase r
  have hs : S.card≤n := by simpa using Finset.card_le_univ S
  have hbound (d : Diagram S) : slots d.val≤2*n := by
    have hd := (mem_diagrams _ _).mp d.property
    have h : d.val.leaves.length=S.card :=
      (List.toFinset_card_of_nodup hd.2.1).symm.trans (congrArg Finset.card hd.2.2)
    have hb := slots_bound d.val; omega
  change Fintype.card (Σ d : Diagram S,Fin 4 × Assignment d.val)≤_
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Diagram S,4*32^(2*n) := by
      apply Finset.sum_le_sum; intro d _
      rw [Fintype.card_prod,Fintype.card_fin,cardinality]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hbound d))
    _ = Fintype.card (Diagram S)*(4*32^(2*n)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((TreeDiagramCount.diagram_count_bound S).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))

theorem full_count {n} (r : Fin n) :
    Fintype.card (Index r)≤16^n*((n+3)^(2*n)*(4*32^(2*n)))^2 := by
  have h := Nat.mul_le_mul (term_count r) (term_count r)
  simp only [Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ColorIndex,pow_two]
  calc
    _ = (2*8)^n*(Fintype.card (Term r)*Fintype.card (Term r)) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

end Color.InclusiveScalarMonomials
