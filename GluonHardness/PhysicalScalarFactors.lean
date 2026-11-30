import GluonHardness.ScalarProductField
import GluonHardness.InclusiveScalarMonomials
import GluonHardness.BinaryScatteringFrame

namespace Color.PhysicalScalarFactors
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeScalarMonomials SeparableTreeVertices RationalPolarizationFrame
open BinaryScatteringPreparation ScalarProductField InclusiveScalarMonomials
open SourceCountingReduction RationalInterpolationRuntime

def prop {n : ℕ} (p : Momenta) (t : Tree n) (a : Bool) : Triple :=
  if a then ((1,0),1) else embed (reciprocal p (mask t.leaves.toFinset))

theorem momentum {n : ℕ} (p : Fin n → R4) (t : Tree n) (h : t.leaves.Nodup) :
    t.momentum p=subsetMomentum p t.leaves.toFinset := by
  rw [tree_momentum_sum,←List.sum_toFinset p h]; rfl

theorem prop_rep {n} (p : Fin n → RationalMomentumHeight.Q4) (t : Tree n) (h : t.leaves.Nodup) (a : Bool) :
    Represents (prop (encoded p) t a) (propFactor (fun i => liftQ (p i)) t a) := by
  cases a
  · have hr := embed_correct (reciprocal_correct p t.leaves.toFinset)
    simp only [prop,propFactor,Bool.false_eq_true,ite_false,Rat.cast_inv] at hr ⊢
    rw [momentum _ t h]
    convert hr using 2
    have hs : subsetMomentum (fun i => liftQ (p i)) t.leaves.toFinset=liftQ (∑ i∈t.leaves.toFinset,p i) := by
      funext u; simp [subsetMomentum,liftQ,Finset.sum_apply]
    rw [hs,dot_cast]
  · exact one_rep

def link {n : ℕ} (p : Momenta) (t u : Tree n) (o i j : Component) : Triple :=
  fromPair (BinaryVertexWeights.add (BinaryVertexWeights.cubic p (mask t.leaves.toFinset) o i j)
    (BinaryVertexWeights.cubic p (mask u.leaves.toFinset) o j i))

theorem link_rep {n} (p : Fin n → RationalMomentumHeight.Q4) (t u : Tree n) (ht : t.leaves.Nodup)
    (hu : u.leaves.Nodup) (o i j : Component) : Represents (link (encoded p) t u o i j)
      (leftWeight o i j (t.momentum (fun a => liftQ (p a)))+rightWeight o i j (u.momentum (fun a => liftQ (p a)))) := by
  rw [momentum _ t ht,momentum _ u hu,←PreparedRankCoefficients.right_form,PreparedRankCoefficients.left_form]
  exact from_rep (BinaryVertexWeights.add_rep (BinaryVertexWeights.cubic_rep p _ o i j)
    (BinaryVertexWeights.cubic_rep p _ o j i))

def factors {n : ℕ} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) :
    (t : Tree n) → Bool → Component → Assignment t → List Triple
  | .leaf i,_,o,_ => [if o.1=c i then embed (frameEntry p i (h i) o.2) else ((0,0),1)]
  | .cubic t u,a,o,(i,j,s,z) => prop p (.cubic t u) a :: link p t u o i j ::
      (factors p h c t false i s ++ factors p h c u false j z)
  | .quartic t u v,a,o,(i,j,k,s,z,w) => prop p (.quartic t u v) a ::
      fromPair (BinaryVertexWeights.quarticPair o i j k) ::
      (factors p h c t false i s ++ factors p h c u false j z ++ factors p h c v false k w)

theorem factors_length {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (t : Tree n) (a : Bool) (o : Component) (s : Assignment t) :
    (factors p h c t a o s).length=t.leaves.length+2*(t.cubicCount+t.quarticCount) := by
  induction t generalizing a o with
  | leaf i => rfl
  | cubic t u it iu => obtain ⟨i,j,s,z⟩ := s
                       simp [factors,it,iu,Tree.leaves,Tree.cubicCount,Tree.quarticCount]; omega
  | quartic t u v it iu iv => obtain ⟨i,j,k,s,z,w⟩ := s
                              simp [factors,it,iu,iv,Tree.leaves,Tree.cubicCount,Tree.quarticCount]; omega

theorem factors_rep {n} (p : Fin n → RationalMomentumHeight.Q4) (h : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (t : Tree n) (ht : t.leaves.Nodup) (a : Bool) (o : Component) (s : Assignment t) :
    Represents (product (factors (encoded p) h c t a o s)) (weight (fun i => liftQ (p i))
      (fun i => liftQ (frame (p i) (h i))) c t a o s) := by
  induction t generalizing a o with
  | leaf i =>
    by_cases hc : o.1=c i
    · simpa [product,factors,weight,hc,liftQ] using embed_correct (frameEntry_correct p i (h i) o.2)
    · simpa [product,factors,weight,hc] using zero_rep
  | cubic t u it iu =>
    obtain ⟨htc,huc,_⟩ := List.nodup_append'.mp ht
    obtain ⟨i,j,s,z⟩ := s
    simp only [factors,product,product_append,weight,mul_assoc]
    exact mul_rep (prop_rep p _ ht a) (mul_rep (link_rep p t u htc huc o i j)
      (mul_rep (it htc false i s) (iu huc false j z)))
  | quartic t u v it iu iv =>
    obtain ⟨htu,hvc,_⟩ := List.nodup_append'.mp ht
    obtain ⟨htc,huc,_⟩ := List.nodup_append'.mp htu
    obtain ⟨i,j,k,s,z,w⟩ := s
    simp only [factors,product,product_append,weight,mul_assoc,associative]
    exact mul_rep (prop_rep p _ ht a) (mul_rep (from_rep (BinaryVertexWeights.quartic_rep o i j k))
      (mul_rep (it htc false i s) (mul_rep (iu huc false j z) (iv hvc false k w))))

def rootEntry {n} (p : Momenta) (h : Fin n → Fin 2) (r : Fin n) (μ : Fin 4) : Triple :=
  let a := frameEntry p r (h r) μ
  embed (if μ=0 then a else BinaryScatteringPreparation.negative a)

theorem root_rep {n} (p : Fin n → RationalMomentumHeight.Q4) (h : Fin n → Fin 2) (r : Fin n) (μ : Fin 4) :
    Represents (rootEntry (encoded p) h r μ) (signedWave (liftQ (frame (p r) (h r))) μ) := by
  have hr := frameEntry_correct p r (h r) μ
  by_cases hz : μ=0
  · simpa [rootEntry,signedWave,hz,liftQ] using embed_correct hr
  · simp only [rootEntry,signedWave,hz,ite_false,liftQ]
    have hneg : Rep (BinaryScatteringPreparation.negative (frameEntry (encoded p) r (h r) μ)) (-frame (p r) (h r) μ) := by
      exact ⟨hr.1,by simp [BinaryScatteringPreparation.negative,value,←hr.2,neg_div]⟩
    simpa only [Rat.cast_neg] using embed_correct hneg

def single {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (j : Term r) :=
  rootEntry p h r j.2.1 :: factors p h c j.1.val true (c r,j.2.1) j.2.2

theorem single_rep {n} (p : Fin n → RationalMomentumHeight.Q4) (h : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (r : Fin n) (j : Term r) : Represents (product (single (encoded p) h c r j))
      (term (fun i => liftQ (p i)) (fun i => liftQ (frame (p i) (h i))) c r j) :=
  mul_rep (root_rep p h r _) (factors_rep p h c _ ((mem_diagrams _ _).mp j.1.property).2.1 _ _ _)

def scalar {n} (p : Momenta) (r : Fin n) (j : Index r) :=
  product (single p j.1 j.2.1 r j.2.2.1 ++ single p j.1 j.2.1 r j.2.2.2)

theorem scalar_rep {n} (p : Fin n → RationalMomentumHeight.Q4) (r : Fin n) (j : Index r) :
    Represents (scalar (encoded p) r j) (contribution (fun i => liftQ (p i)) (fun i a => liftQ (frame (p i) a)) r j) := by
  rw [scalar,product_append]
  exact mul_rep (single_rep p _ _ r _) (single_rep p _ _ r _)

theorem single_length {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (j : Term r) :
    (single p h c r j).length≤3*n+1 := by
  have hv := j.1.val.leaves_length_eq_vertices
  have hd := (mem_diagrams _ _).mp j.1.property
  have hc := (List.toFinset_card_of_nodup hd.2.1).symm.trans (congrArg Finset.card hd.2.2)
  have hn : (Finset.univ.erase r).card≤n := by simpa using (Finset.univ.erase r).card_le_univ
  simp only [single,List.length_cons,factors_length]; omega

theorem rounded {n} (p : Fin n → RationalMomentumHeight.Q4) (r : Fin n) (j : Index r) (b : ℕ) :
    |DyadicCircuitEvaluation.decode b (BinaryQuadraticRounding.approximate b (toPair (scalar (encoded p) r j)))-
      contribution (fun i => liftQ (p i)) (fun i a => liftQ (frame (p i) a)) r j|≤1/(2:ℝ)^b := by
  obtain ⟨hr,hi,hv⟩ := scalar_rep p r j
  rw [←hv]
  exact BinaryQuadraticRounding.approximate_error b _ hr hi

end Color.PhysicalScalarFactors
