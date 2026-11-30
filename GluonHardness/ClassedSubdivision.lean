import GluonHardness.SubdivisionInterpolation

/-! One-variable encoding of a fixed number of edge classes, using actual proper
path colorings. This does not assert a source reduction or planar embedding. -/
noncomputable section
namespace ClassedSubdivision
open Polynomial SubdivisionInterpolation
open scoped BigOperators

abbrev Colorings {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (B j : Nat) := Σ c : VertexColors v, ∀ i : Fin e,
      PathTransfer.EndpointColorings 64 (2*(j*B^(classes i).val)) (c (g.left i)) (c (g.right i))

def count {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (B j : Nat) : Nat :=
  Fintype.card (Colorings g classes B j)

def factor {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (B : Nat) (c : VertexColors v) (i : Fin e) : Rat[X] :=
  X^(B^(classes i).val)-1+C (64*delta g c i)

def encodedPolynomial {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (B : Nat) : Rat[X] :=
  ∑ c : VertexColors v,∏ i : Fin e,factor g classes B c i

theorem count_transfer {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (B j : Nat) :
    (count g classes B j : Rat)=∑ c : VertexColors v,∏ i : Fin e,
      (PathTransfer.evenAlpha (j*B^(classes i).val)+delta g c i) := by
  unfold count
  simp only [Fintype.card_sigma,Fintype.card_pi,Nat.cast_sum,Nat.cast_prod]
  change (∑ c : VertexColors v,∏ i : Fin e,
    (PathTransfer.pathColoringCount 64 (2*(j*B^(classes i).val)) (c (g.left i)) (c (g.right i)) : Rat))=_
  simp only [PathTransfer.even_pathColoringCount,delta]

theorem path_factor {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (B j : Nat) (c : VertexColors v) (i : Fin e) :
    (factor g classes B c i).eval ((63 : Rat)^(2*j))=
      64*(PathTransfer.evenAlpha (j*B^(classes i).val)+delta g c i) := by
  simp only [factor,eval_add,eval_sub,eval_pow,eval_X,eval_one,eval_C,PathTransfer.evenAlpha,← pow_mul]
  rw [show 2*j*B^(classes i).val=2*(j*B^(classes i).val) by ring]
  ring

theorem subdivision_identity {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) (B j : Nat) :
    (encodedPolynomial g classes B).eval ((63 : Rat)^(2*j))=(64 : Rat)^e*count g classes B j := by
  simp only [encodedPolynomial,eval_finsetSum,eval_prod,path_factor,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← Finset.mul_sum,count_transfer]

theorem factor_degree {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (B : Nat) (c : VertexColors v) (i : Fin e) :
    (factor g classes B c i).natDegree≤B^(classes i).val := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp only [natDegree_C]
    omega

theorem encoded_degree {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7)
    (B : Nat) (hB : 1≤B) : (encodedPolynomial g classes B).natDegree≤e*B^6 := by
  apply natDegree_sum_le_of_forall_le
  intro c _
  apply (natDegree_prod_le _ _).trans
  calc
    (∑ i : Fin e,(factor g classes B c i).natDegree)≤∑ i : Fin e,B^6 := by
      apply Finset.sum_le_sum
      intro i _
      exact (factor_degree g classes B c i).trans (Nat.pow_le_pow_right hB (by have := (classes i).isLt; omega))
    _ = e*B^6 := by simp


def node (i : Nat) : Rat := (63 : Rat)^(2*(i+1))

theorem node_injective : Function.Injective node := by
  apply StrictMono.injective
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num) (by omega : 2*(i+1)<2*(j+1))

theorem exact_interpolation {v e : Nat} (g : EdgeList v e) (classes : Fin e → Fin 7) :
    encodedPolynomial g classes (e+1)=
      Lagrange.interpolate Finset.univ (fun i : Fin (e*(e+1)^6+1) => node i.val)
        (fun i => (64 : Rat)^e*count g classes (e+1) (i.val+1)) := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact (node_injective.comp Fin.val_injective).injOn
  · exact degree_lt_node_count _ (encoded_degree g classes (e+1) (by omega))
  · intro i _
    exact subdivision_identity g classes (e+1) (i.val+1)

#print axioms exact_interpolation

#print axioms subdivision_identity
#print axioms encoded_degree
end ClassedSubdivision
