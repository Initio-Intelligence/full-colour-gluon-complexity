import GluonHardness.MHVChartCurrents

noncomputable section
namespace Color.MHVMixedChart
open FourGluonSeed (R4 dot)
open TreeComplexAmplitude SpinorEikonal PhysicalHelicitySpinors MHVSpinorVertices MHVMomentumChart
open MHVPrefixTransport OrderedFeynmanCurrents MHVChartCurrents
abbrev seedWave (d : Data) := dyad d.q d.ref

theorem seed_join (d : Data) (k : ℕ) (z : ℂ) :
    cubic d.p₀ (momentum d.p 0 (k+1)) (seedWave d) (z • vector d 0 (k+1))=
      (bracket d.ref (V d.v (k+1))*z) • vector d 0 (k+1) := by
  have h := PhysicalSeparatedVertices.cubic_scale d.p₀ (momentum d.p 0 (k+1)) 1 z (seedWave d) (vector d 0 (k+1))
  rw [one_smul,one_mul] at h
  have hh := seed d.q d.ref d.p₀ (momentum d.p 0 (k+1)) (seed_slice d)
  simp only [sliced] at hh
  rw [h]; change z • cubic _ _ _ _=_
  rw [show cubic d.p₀ (momentum d.p 0 (k+1)) (seedWave d) (vector d 0 (k+1))=
    bracket d.ref (MHVOrderedRecursion.block d.v 0 (k+1)) • vector d 0 (k+1) from hh,smul_smul]
  simp [MHVOrderedRecursion.block,mul_comm]

theorem mixed_join (d : Data) (k : ℕ) (j : Fin k) (A B : ℂ) :
    cubic (d.p₀+momentum d.p 0 (j.val+1)) (momentum d.p (j.val+1) (k-j.val))
      (A • vector d 0 (j.val+1)) (B • vector d (j.val+1) (k-j.val))=
      (MHVOrderedRecursion.cross d.v 0 k j.val*(A*B)) • vector d 0 (k+1) := by
  have h := join d.q A B (d.p₀+momentum d.p 0 (j.val+1)) (momentum d.p (j.val+1) (k-j.val))
  have he : d.p₀+momentum d.p 0 (j.val+1)+momentum d.p (j.val+1) (k-j.val)=d.p₀+momentum d.p 0 (k+1) := by
    rw [add_assoc,show momentum d.p (j.val+1) (k-j.val)=momentum d.p (0+(j.val+1)) (k-j.val) by simp,
      ←OrderedFeynmanCurrents.append,show j.val+1+(k-j.val)=k+1 by omega]
  simpa only [he,mixed_slice,sliced,vector,MHVOrderedRecursion.cross,MHVOrderedRecursion.block,Nat.zero_add] using h

theorem mixed_source (d : Data) (N : ℕ) (hx : ∀ i<N,delta d.x i≠0)
    (hp : ∀ b k,0<k → b+k≤N → massSq (momentum d.p b (k+1))≠0)
    (hm : ∀ i<N,mixedM d i≠0) (k : ℕ) (hk : k≤N) :
    mixedSource d.p (wave d) d.p₀ (seedWave d) k=
      MHVOrderedRecursion.amputated d.a d.ref d.e d.x d.v k • vector d 0 (k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    unfold mixedSource mixedCuts MHVOrderedRecursion.amputated
    rw [positive_current d N hx hp 0 k (by omega),seed_join,add_smul,←Fin.sum_univ_eq_sum_range,Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    have hj' : j.val<N := by omega
    have hM := MHVOrderedRecursion.one_minus d.a d.ref d.e d.x d.v j.val (fun i hi => hx i (by omega)) (hm _ hj')
    have hj : mixedCurrent d.p (wave d) d.p₀ (seedWave d) j.val=
        MHVOrderedRecursion.mixed d.a d.ref d.e d.x d.v j.val • vector d 0 (j.val+1) := by
      rw [mixed_relation,ih j.val j.isLt (by omega),←hM,mixed_square,smul_smul,
        ←mul_assoc,←show mass d.a d.x d.v j.val=mixedM d j.val from rfl,inv_mul_cancel₀ (show mass d.a d.x d.v j.val ≠ 0 from hm _ hj'),one_mul]
    dsimp only
    rw [hj,positive_current d N hx hp (j.val+1) (k-j.val-1) (by omega)]
    simpa only [show k-j.val-1+1=k-j.val by omega,MHVOrderedRecursion.positive] using
      mixed_join d k j (MHVOrderedRecursion.mixed d.a d.ref d.e d.x d.v j.val)
        (MHVOrderedRecursion.factor d.e d.x (j.val+1) (k-j.val-1))

theorem on_shell (d : Data) (k : ℕ) (hx : ∀ i<k,delta d.x i≠0)
    (hp : ∀ b j,0<j → b+j≤k → massSq (momentum d.p b (j+1))≠0)
    (hm : ∀ i<k,mixedM d i≠0) (xroot : ℂ)
    (hs : d.a+U d.x d.v (k+1)=xroot • V d.v (k+1)) (hne : xroot≠d.x k) :
    mixedSource d.p (wave d) d.p₀ (seedWave d) k=
      ((bracket d.ref d.a/(xroot-d.x k))*MHVOrderedRecursion.positive d.e d.x 0 k) • vector d 0 (k+1) := by
  rw [mixed_source d k hx hp hm k le_rfl,MHVOrderedRecursion.on_shell d.a d.ref d.e d.x d.v k xroot hx hm hs hne]

end Color.MHVMixedChart
