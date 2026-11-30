import GluonHardness.MHVOrderedRecursion

noncomputable section
namespace Color.MHVMomentumChart
open FourGluonSeed TreeComplexAmplitude SpinorEikonal PhysicalHelicitySpinors MHVSpinorVertices
open ProjectedColorChain MHVPrefixTransport

def coordinate (q t s : PhysicalHelicitySpinors.S) := bracket s t/bracket q s
def dotted (q s d : PhysicalHelicitySpinors.S) := bracket q s • d

theorem spinor_split (q t s : PhysicalHelicitySpinors.S) (h : bracket q t=1) (hr : bracket q s≠0) :
    s=bracket q s • (t+coordinate q t s • q) := by
  funext i; simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,coordinate]
  field_simp [hr]
  unfold bracket at h ⊢
  fin_cases i
  · change s 0 = (q 0*s 1-q 1*s 0)*t 0+(s 0*t 1-s 1*t 0)*q 0;  linear_combination -(s 0)*h
  · change s 1 = (q 0*s 1-q 1*s 0)*t 1+(s 0*t 1-s 1*t 0)*q 1;  linear_combination -(s 1)*h

theorem difference (q t u v : PhysicalHelicitySpinors.S) (h : bracket q t=1) (hu : bracket q u≠0) (hv : bracket q v≠0) :
    coordinate q t u-coordinate q t v=bracket u v/(bracket q u*bracket q v) := by
  unfold coordinate; field_simp [hu,hv]
  have hs := schouten u t q v
  unfold bracket at *
  linear_combination (u 0*v 1-u 1*v 0)*h

theorem momentum_split (q t s d : PhysicalHelicitySpinors.S) (h : bracket q t=1) (hr : bracket q s≠0) :
    dyad s d=dyad t (dotted q s d)+dyad q (coordinate q t s • dotted q s d) := by
  conv_lhs => rw [spinor_split q t s h hr,scale_dyad,add_dyad,scale_dyad]
  simp only [dotted,dyad_scale,smul_add,smul_smul,mul_comm]

theorem mass_squared (q t A B : PhysicalHelicitySpinors.S) (h : bracket q t=1) :
    cdot (dyad t B+dyad q A) (dyad t B+dyad q A)=bracket A B := by
  have hh (u v w : C4) : cdot (u+v) w=cdot u w+cdot v w := by simp [cdot]; ring
  have hh' (u v w : C4) : cdot u (v+w)=cdot u v+cdot u w := by simp [cdot]; ring
  rw [hh,hh',hh']; simp [dot_dyad,h,alt t q,alt B A] <;> ring

theorem sum_dyad {α : Type*} (s : Finset α) (q : PhysicalHelicitySpinors.S) (d : α → PhysicalHelicitySpinors.S) :
    (∑ i∈s,dyad q (d i))=dyad q (∑ i∈s,d i) := by
  classical
  have hzero : dyad q 0=0 := by funext i; fin_cases i <;> simp [dyad,Matrix.cons_val_two,Matrix.cons_val_three]
  induction s using Finset.induction_on <;> simp_all [dyad_add]

theorem momentum_prefix (q t a : PhysicalHelicitySpinors.S) (s d : ℕ → PhysicalHelicitySpinors.S)
    (h : bracket q t=1) (k : ℕ) (hr : ∀ i<k,bracket q (s i)≠0) :
    dyad q a+∑ i∈Finset.range k,dyad (s i) (d i)=
      dyad t (V (fun i => dotted q (s i) (d i)) k)+dyad q (a+U (fun i => coordinate q t (s i))
        (fun i => dotted q (s i) (d i)) k) := by
  have hh := Finset.sum_congr rfl (fun i (hi : i∈Finset.range k) => momentum_split q t (s i) (d i) h (hr i (Finset.mem_range.mp hi)))
  rw [hh,Finset.sum_add_distrib,sum_dyad,sum_dyad,dyad_add]
  unfold V U; abel

theorem shell_data (q t a root dr : PhysicalHelicitySpinors.S) (s d : ℕ → PhysicalHelicitySpinors.S)
    (h : bracket q t=1) (k : ℕ) (hr : ∀ i<k,bracket q (s i)≠0) (hroot : bracket q root≠0)
    (hc : dyad q a+(∑ i∈Finset.range k,dyad (s i) (d i))= -dyad root dr) :
    let v := fun i => dotted q (s i) (d i)
    V v k= -(dotted q root dr) ∧ a+U (fun i => coordinate q t (s i)) v k=coordinate q t root • V v k := by
  dsimp only
  rw [momentum_prefix q t a s d h k hr,momentum_split q t root dr h hroot] at hc
  have hneg (w : PhysicalHelicitySpinors.S) (P : C4) : slice w (-P)= -slice w P := by
    simpa only [neg_one_smul] using slice_scale w P (-1)
  have hq := congrArg (slice q) hc
  have ht := congrArg (slice t) hc
  simp only [slice_add,slice_dyad,h,self,one_smul,zero_smul,add_zero,hneg] at hq
  simp only [slice_add,slice_dyad,h,alt t q,self,neg_one_smul,zero_smul,zero_add,hneg] at ht
  exact ⟨hq,by rw [hq,smul_neg]; simpa using congrArg Neg.neg ht⟩

end Color.MHVMomentumChart
