import GluonHardness.OrderedFeynmanCurrents

noncomputable section
namespace Color.MHVChartCurrents
open FourGluonSeed (R4 dot)
open TreeComplexAmplitude SpinorEikonal PhysicalHelicitySpinors MHVSpinorVertices
open MHVMomentumChart MHVPrefixTransport OrderedFeynmanCurrents

structure Data where
  q : RealNullSpinors.Spinor
  t : RealNullSpinors.Spinor
  a : RealNullSpinors.Spinor
  ref : RealNullSpinors.Spinor
  p₀ : R4
  p : ℕ → R4
  v : ℕ → RealNullSpinors.Spinor
  x : ℕ → ℂ
  e : ℕ → ℂ
  unit : bracket q t=1
  seed_rep : lift p₀=dyad q a
  rep : ∀ i,lift (p i)=dyad t (v i)+dyad q (x i • v i)

def wave (d : Data) (i : ℕ) := d.e i • dyad d.q (d.v i)
def vector (d : Data) (b k : ℕ) := dyad d.q (MHVOrderedRecursion.block d.v b k)
def mixedM (d : Data) (k : ℕ) := MHVPrefixTransport.mass d.a d.x d.v k

theorem lift_momentum (d : Data) (b k : ℕ) :
    lift (momentum d.p b k)=dyad d.t (MHVOrderedRecursion.block d.v b k)+
      dyad d.q (U (fun i => d.x (b+i)) (fun i => d.v (b+i)) k) := by
  have hs : lift (momentum d.p b k)=∑ i∈Finset.range k,lift (d.p (b+i)) := by
    funext j; simp [momentum,lift,Finset.sum_apply]
  rw [hs]; simp_rw [d.rep]; rw [Finset.sum_add_distrib,sum_dyad,sum_dyad]; rfl

theorem sliced (d : Data) (b k : ℕ) :
    slice d.q (lift (momentum d.p b k))=MHVOrderedRecursion.block d.v b k := by
  rw [lift_momentum,slice_add,slice_dyad,slice_dyad,d.unit,self]; simp

theorem square (d : Data) (b k : ℕ) : massSq (momentum d.p b (k+1)) =
    MHVPrefixTransport.mass 0 (fun i => d.x (b+i)) (fun i => d.v (b+i)) k := by
  rw [massSq,←cdot_lift,lift_momentum,mass_squared _ _ _ _ d.unit,mass,zero_add]; rfl

theorem seed_slice (d : Data) : slice d.q (lift d.p₀)=0 := by rw [d.seed_rep,slice_dyad,self,zero_smul]
theorem mixed_slice (d : Data) (k : ℕ) :
    slice d.q (lift (d.p₀+momentum d.p 0 k))=V d.v k := by
  rw [lift_add,slice_add,seed_slice,sliced,zero_add]; simp [MHVOrderedRecursion.block]
theorem mixed_square (d : Data) (k : ℕ) : massSq (d.p₀+momentum d.p 0 (k+1))=mixedM d k := by
  rw [massSq,←cdot_lift,lift_add,d.seed_rep,lift_momentum]
  have h (B A : RealNullSpinors.Spinor) :
      dyad d.q d.a+(dyad d.t B+dyad d.q A)=dyad d.t B+dyad d.q (d.a+A) := by rw [dyad_add]; abel
  rw [h,mass_squared _ _ _ _ d.unit]; simp [mixedM,mass,MHVOrderedRecursion.block]

theorem join (q : RealNullSpinors.Spinor) (A B : ℂ) (p r : R4) :
    cubic p r (A • dyad q (slice q (lift p))) (B • dyad q (slice q (lift r))) =
      (bracket (slice q (lift p)) (slice q (lift r))*(A*B)) • dyad q (slice q (lift (p+r))) := by
  rw [PhysicalSeparatedVertices.cubic_scale,same_reference,smul_smul,mul_comm]

theorem pos_join (d : Data) (b k : ℕ) (j : Fin k) (A B : ℂ) :
    cubic (momentum d.p b (j.val+1)) (momentum d.p (b+j.val+1) (k-j.val))
      (A • vector d b (j.val+1)) (B • vector d (b+j.val+1) (k-j.val))=
      (MHVOrderedRecursion.cross d.v b k j.val*(A*B)) • vector d b (k+1) := by
  have h := join d.q A B (momentum d.p b (j.val+1)) (momentum d.p (b+j.val+1) (k-j.val))
  have he : momentum d.p b (j.val+1)+momentum d.p (b+j.val+1) (k-j.val)=momentum d.p b (k+1) := by
    rw [show b+j.val+1=b+(j.val+1) by omega,←OrderedFeynmanCurrents.append,show j.val+1+(k-j.val)=k+1 by omega]
  simpa only [he,sliced,vector,MHVOrderedRecursion.cross] using h

theorem positive_current (d : Data) (N : ℕ) (hx : ∀ i<N,delta d.x i≠0)
    (hm : ∀ b k,0<k → b+k≤N → massSq (momentum d.p b (k+1))≠0) (b k : ℕ) (hb : b+k≤N) :
    OrderedFeynmanCurrents.current d.p (wave d) b k=MHVOrderedRecursion.factor d.e d.x b k • vector d b (k+1) := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    cases k with
    | zero => rw [OrderedFeynmanCurrents.current]; simp [wave,MHVOrderedRecursion.factor,vector,MHVOrderedRecursion.block,V]
    | succ k =>
      rw [OrderedFeynmanCurrents.current]
      have hsum : sumCuts d.p b (k+1) (fun j => OrderedFeynmanCurrents.current d.p (wave d) b j.val)
          (fun j => OrderedFeynmanCurrents.current d.p (wave d) (b+j.val+1) (k-j.val))=
          (massSq (momentum d.p b (k+2))*MHVOrderedRecursion.factor d.e d.x b (k+1)) • vector d b (k+2) := by
        rw [square,MHVOrderedRecursion.all_plus _ _ _ _ _ (fun j hj => hx _ (by omega)),
          ←Fin.sum_univ_eq_sum_range,Finset.sum_smul,sumCuts]
        apply Finset.sum_congr rfl; intro j _
        have h₁ := ih j.val j.isLt b (by omega)
        have h₂ := ih (k-j.val) (by omega) (b+j.val+1) (by omega)
        rw [h₁,h₂]
        have hs : k-j.val+1=k+1-j.val := by omega
        have he : k+1-j.val-1=k-j.val := by omega
        simpa only [hs,he] using pos_join d b (k+1) j (MHVOrderedRecursion.factor d.e d.x b j.val)
          (MHVOrderedRecursion.factor d.e d.x (b+j.val+1) (k-j.val))
      rw [hsum,smul_smul,←mul_assoc,inv_mul_cancel₀ (hm b (k+1) (by omega) hb),one_mul]

end Color.MHVChartCurrents
