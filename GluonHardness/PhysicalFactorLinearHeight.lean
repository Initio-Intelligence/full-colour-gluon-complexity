import GluonHardness.PhysicalScalarWordBounds
import GluonHardness.LinearFractionHeight

noncomputable section
namespace Color.PhysicalFactorLinearHeight
open FourGluonSeed SeparableTreeVertices BinaryScatteringPreparation SourceCountingReduction RationalInterpolationRuntime
open GaussianRecoveryRuntime FractionWordHeight LinearFractionHeight TreeAmplitudeModel InclusiveScalarMonomials
open ScalarFactorMachine

structure Case where
  n : ℕ
  L : ℕ
  p : Fin n → RationalMomentumHeight.Q4
  hp : ∀ i,RationalMomentumHeight.Height L (p i)
  args : Args
  eq_input : args.1=encoded p

def W (x : Case) := (x.n+1)*(x.L+1)
def P (x : Case) := x.args.1

theorem item_fit (i j : Case → ℕ) : Fits W (fun x => item (P x) (i x) (j x)) := by
  refine ⟨1,fun x => ?_⟩
  have hbound (u : Fin x.n) (v : Fin 4) : Bound x.L (rat (x.p u v)) := by
    refine ⟨?_,?_⟩
    · exact_mod_cast (show ((x.p u v).num.natAbs:ℤ)≤(2:ℤ)^x.L by rw [Int.natCast_natAbs]; exact (x.hp u v).1)
    · simpa [rat] using (x.hp u v).2
  apply mono (b:=x.L) _ (by unfold W; nlinarith)
  dsimp only [P,item]; rw [x.eq_input]
  by_cases hi : i x<x.n
  · simp only [encoded,List.getD_ofFn_of_lt _ hi]
    unfold component; split_ifs <;> exact hbound _ _
  · simp only [encoded,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_none]
    unfold component zero4; split_ifs <;> exact zero _

theorem coord_fit (s : Case → Mask) (j : Fin 4) : Fits W (fun x => BinaryScatteringPreparation.coord (P x) (s x) j) := by
  refine ⟨1,fun x => ?_⟩; dsimp only [P]; rw [x.eq_input]
  exact mono (input x.p x.hp (s x) j) (by unfold W; omega)

private theorem if_fit {f g : Case → Fraction} (p : Case → Prop) [DecidablePred p] (hf : Fits W f) (hg : Fits W g) :
    Fits W (fun x => if p x then f x else g x) := by
  simpa only [decide_eq_true_eq] using choose (fun x => decide (p x)) hf hg

private theorem component_cond (p : Prop) [Decidable p] (a b : Four) (i : ℕ) :
    component (if p then a else b) i = if p then component a i else component b i := by split <;> rfl

private theorem select4 (j : Case → ℕ) {a b c d : Case → Fraction}
    (ha : Fits W a) (hb : Fits W b) (hc : Fits W c) (hd : Fits W d) :
    Fits W (fun x => component ((a x,b x),(c x,d x)) (j x)) :=
  if_fit _ ha (if_fit _ hb (if_fit _ hc hd))

theorem frame_fit (i a j : Case → ℕ) : Fits W (fun x => frameEntry (P x) (i x) (a x) (j x)) := by
  let d k x := mulFraction (item (P x) (i x) k) (invert (item (P x) (i x) 0))
  have hd (k) : Fits W (d k) := times (item_fit i _) (inverse (item_fit i _))
  let t u v x := mulFraction (mulFraction (d u x) (d v x)) (invert (subFraction (1,1) (d 3 x)))
  have ht (u v) : Fits W (t u v) := times (times (hd u) (hd v)) (inverse (minus (const _) (hd 3)))
  let diag k x := subFraction (1,1) (t k k x)
  have hdiag k : Fits W (diag k) := minus (const _) (ht k k)
  have hzero : Fits W (fun _ => ((0,1):Fraction)) := const _
  have hone : Fits W (fun _ => ((1,1):Fraction)) := const _
  have hoff := opposite (ht 1 2)
  unfold frameEntry
  dsimp only
  simp only [component_cond]
  apply if_fit
  · exact if_fit _ (select4 j hzero hone hzero hzero) (select4 j hzero hzero hone hzero)
  · exact if_fit _ (select4 j hzero (hdiag 1) hoff (hd 1)) (select4 j hzero hoff (hdiag 2) (hd 2))

theorem inv_fit (s : Case → Mask) : Fits W (fun x => reciprocal (P x) (s x)) := by
  have sq (k : Fin 4) := times (coord_fit s k) (coord_fit s k)
  exact inverse (minus (minus (minus (sq 0) (sq 1)) (sq 2)) (sq 3))

theorem cubic_fit (s : Case → Mask) (o i j : Case → Component) :
    FitsPair W (fun x => BinaryVertexWeights.cubic (P x) (s x) (o x) (i x) (j x)) := by
  let coeff := fun z : BinaryVertexWeights.Quad => BinaryVertexWeights.liftPair (ExactColorWeightField.leftBasis
    z.1.1.1 z.1.1.2 z.1.2 z.2.2)
  have hh (k : Fin 4) := pair_scale (coord_fit s k) (pair_const coeff (fun x => (((o x,i x),j x),(0,k))))
  exact pair_add (pair_add (pair_add (hh 0) (hh 1)) (hh 2)) (hh 3)

theorem factors_fit : FitsTriple W (fun x => evaluate x.args) := by
  have wave := frame_fit (fun x => (index x.args).1) (fun x => (index x.args).2.1) (fun x => (index x.args).2.2)
  let o := fun x : Case => (vertex x.args).1.1.1
  let i := fun x : Case => (vertex x.args).1.1.2
  let j := fun x : Case => (vertex x.args).1.2
  have ll := cubic_fit (fun x => x.args.2.1) o i j
  have rr := cubic_fit (fun x => x.args.2.2.1) o j i
  have q := pair_const (W:=W) (fun z : BinaryVertexWeights.Quad => BinaryVertexWeights.quarticPair z.1.1.1 z.1.1.2 z.1.2 z.2)
    (fun x : Case => vertex x.args)
  have tc (p : Case → Prop) [DecidablePred p] {f g} (hf : FitsTriple W f) (hg : FitsTriple W g) :
      FitsTriple W (fun x => if p x then f x else g x) := by
    simpa only [decide_eq_true_eq] using triple_choose (fun x => decide (p x)) hf hg
  unfold evaluate
  apply tc _ (triple_embed (const (0,1)))
  apply tc _ (triple_embed (const (1,1)))
  apply tc _ (triple_embed wave)
  apply tc _ (triple_embed (opposite wave))
  apply tc _ (triple_embed (inv_fit (fun x => x.args.2.1)))
  exact tc _ (triple_pair (pair_add ll rr)) (triple_pair q)

theorem sharp : ∃ C : ℕ,∀ {n L} (p : Fin n → RationalMomentumHeight.Q4) (_ : ∀ i,RationalMomentumHeight.Height L (p i))
    (r : Fin n) (j : Index r), ScalarProductField.Height (C*(n+1)^2*(L+1)) (PhysicalScalarFactors.scalar (encoded p) r j) := by
  obtain ⟨C,hC⟩ := factors_fit
  refine ⟨12*(C+2),?_⟩
  intro n L p hp r j
  let b := C*((n+1)*(L+1)+1)
  have hb {z} (hz : PhysicalScalarWordBounds.occurs n (encoded p) z) : ScalarProductField.Height b z := by
    obtain ⟨a,ha,_,rfl⟩ := hz
    exact hC ⟨n,L,p,hp,a,ha⟩
  let f := fun s => PhysicalScalarFactors.single (encoded p) j.1 j.2.1 r s
  have h := ScalarProductField.product_height (f j.2.2.1++f j.2.2.2) b (fun z hz => hb
    ((List.mem_append.mp hz).elim (PhysicalScalarWordBounds.all_factors _ _ _ _ _ z) (PhysicalScalarWordBounds.all_factors _ _ _ _ _ z)))
  have hl := PhysicalScalarFactors.single_length (encoded p) j.1 j.2.1 r j.2.2.1
  have hr := PhysicalScalarFactors.single_length (encoded p) j.1 j.2.1 r j.2.2.2
  have ht : (f j.2.2.1++f j.2.2.2).length≤6*(n+1) := by simp only [List.length_append,f]; omega
  have hle := Nat.mul_le_mul_left (b+2) ht
  have hbb : (b+2)*(6*(n+1))≤12*(C+2)*(n+1)^2*(L+1) := by
    dsimp only [b]
    ring_nf
    omega
  have hz := Nat.pow_le_pow_right (by decide : 0<2) (hle.trans hbb)
  exact ⟨h.1.trans hz,h.2.1.trans hz,h.2.2.trans hz⟩

end Color.PhysicalFactorLinearHeight
