import GluonHardness.ScalarFactorMachine
import GluonHardness.StreamingAccumulator

namespace Color.PhysicalScalarWordBounds
open Turing.MultiTapeTM ScalarFactorMachine ScalarProductField PhysicalScalarFactors
open BinaryScatteringPreparation TreeScalarMonomials InclusiveScalarMonomials
open FourGluonSeed TreeAmplitudeModel SeparableTreeVertices

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def occurs (n : ℕ) (p : Momenta) (z : Triple) : Prop :=
  ∃ x : Args,x.1=p ∧ Small n x ∧ evaluate x=z

private def base (p : Momenta) (s t : Mask) (i a j : ℕ) (o l r k : Component) (tag : ℕ) : Args :=
  (p,s,t,(i,a,j),(((o,l),r),k),tag)

private theorem small {n : ℕ} (p : Momenta) (s t : Mask) (i a j : ℕ) (o l r k : Component) (z : ℕ)
    (hs : s.length≤n) (ht : t.length≤n) (hi : i≤n) (ha : a≤1) (hj : j≤3) (hz : z≤6) :
    Small n (base p s t i a j o l r k z) := ⟨hs,ht,hi,ha,hj,hz⟩

private def O : Component := (0,0)

private theorem constants (n : ℕ) (p : Momenta) : occurs n p ((0,0),1) ∧ occurs n p ((1,0),1) := by
  constructor
  · exact ⟨base p [] [] 0 0 0 O O O O 0,rfl,by apply small <;> simp,rfl⟩
  · exact ⟨base p [] [] 0 0 0 O O O O 1,rfl,by apply small <;> simp,rfl⟩

private theorem entry {n : ℕ} (p : Momenta) (i : Fin n) (a : Fin 2) (μ : Fin 4) :
    occurs n p (ScalarProductField.embed (frameEntry p i a μ)) ∧
      occurs n p (ScalarProductField.embed (negative (frameEntry p i a μ))) := by
  constructor <;> (first | refine ⟨base p [] [] i a μ O O O O 2,rfl,?_,rfl⟩
                         | refine ⟨base p [] [] i a μ O O O O 3,rfl,?_,rfl⟩) <;>
    apply small <;> first | omega | simp

private theorem propagator {n : ℕ} (p : Momenta) (t : TreeAmplitudeModel.Tree n) (a : Bool) : occurs n p (prop p t a) := by
  cases a
  · refine ⟨base p (mask t.leaves.toFinset) [] 0 0 0 O O O O 4,rfl,?_,rfl⟩
    apply small <;> simp [mask]
  · exact (constants n p).2

private theorem cubicFactor {n : ℕ} (p : Momenta) (t u : TreeAmplitudeModel.Tree n) (o i j : Component) :
    occurs n p (link p t u o i j) := by
  refine ⟨base p (mask t.leaves.toFinset) (mask u.leaves.toFinset) 0 0 0 o i j O 5,rfl,?_,rfl⟩
  apply small <;> simp [mask]

private theorem quarticFactor (n : ℕ) (p : Momenta) (o i j k : Component) :
    occurs n p (fromPair (BinaryVertexWeights.quarticPair o i j k)) := by
  refine ⟨base p [] [] 0 0 0 o i j k 6,rfl,?_,rfl⟩
  apply small <;> simp

attribute [local irreducible] occurs frameEntry

theorem factor_occurs {n : ℕ} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (t : TreeAmplitudeModel.Tree n)
    (a : Bool) (o : Component) (s : Assignment t) : ∀ x∈factors p h c t a o s,occurs n p x := by
  induction t generalizing o a with
  | leaf i =>
    by_cases hc : o.1=c i
    · simpa [factors,hc] using (entry p i (h i) o.2).1
    · simpa [factors,hc] using (constants n p).1
  | cubic t u it iu =>
    obtain ⟨i,j,s,z⟩ := s
    simp only [factors,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨propagator p _ a,cubicFactor p t u o i j,it false i s,iu false j z⟩
  | quartic t u v it iu iv =>
    obtain ⟨i,j,k,s,z,w⟩ := s
    simp only [factors,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨propagator p _ a,quarticFactor n p o i j k,⟨it false i s,iu false j z⟩,iv false k w⟩

theorem all_factors {n : ℕ} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (s : Term r) :
    ∀ x∈single p h c r s,occurs n p x := by
  intro z hz
  rcases List.mem_cons.mp hz with hz | hz
  · subst z
    unfold rootEntry
    by_cases hh : s.2.1=0
    · simpa only [if_pos hh] using (entry p r (h r) s.2.1).1
    · simpa only [if_neg hh] using (entry p r (h r) s.2.1).2
  · exact factor_occurs _ _ _ _ _ _ _ _ hz

theorem scalar_height : ∃ P : Polynomial ℕ,∀ {n : ℕ} (p : Momenta) (r : Fin n) (j : Index r),
    Height ((P.eval ((momsEnc p).length+n)+2)*(6*n+2)) (scalar p r j) := by
  obtain ⟨P,hP⟩ := ScalarFactorMachine.bounded
  refine ⟨P,?_⟩
  intro n p r j
  let b := P.eval ((momsEnc p).length+n)
  have hh (x : Triple) (hx : occurs n p x) : Height b x := by
    unfold occurs at hx
    obtain ⟨a,rfl,hs,rfl⟩ := hx; exact hP n a hs
  have h := product_height (single p j.1 j.2.1 r j.2.2.1 ++ single p j.1 j.2.1 r j.2.2.2) b
    (fun x hx => hh x ((List.mem_append.mp hx).elim (all_factors _ _ _ _ _ x) (all_factors _ _ _ _ _ x)))
  have hl := single_length p j.1 j.2.1 r j.2.2.1
  have hr := single_length p j.1 j.2.1 r j.2.2.2
  rw [List.length_append] at h
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left (b+2) (show
    (single p j.1 j.2.1 r j.2.2.1).length+(single p j.1 j.2.1 r j.2.2.2).length≤6*n+2 by omega))
  exact ⟨h.1.trans ht,h.2.1.trans ht,h.2.2.trans ht⟩

end Color.PhysicalScalarWordBounds
