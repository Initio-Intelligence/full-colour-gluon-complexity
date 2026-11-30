import GluonHardness.MHVPrefixTransport

noncomputable section
namespace Color.MHVSpinorVertices
open FourGluonSeed TreeComplexAmplitude PhysicalHelicitySpinors SpinorEikonal MHVPrefixTransport
open PhysicalSeparatedVertices

def slice (q : PhysicalHelicitySpinors.S) (P : C4) : PhysicalHelicitySpinors.S :=
  ![q 0*(P 1+Complex.I*P 2)-q 1*(P 0+P 3),q 0*(P 0-P 3)-q 1*(P 1-Complex.I*P 2)]

theorem dyad_add (q u v : PhysicalHelicitySpinors.S) : dyad q (u+v)=dyad q u+dyad q v := by
  funext μ; fin_cases μ <;> simp [dyad,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
theorem dyad_scale (q u : PhysicalHelicitySpinors.S) (s : ℂ) : dyad q (s • u)=s • dyad q u := by
  funext μ; fin_cases μ <;> simp [dyad,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
theorem add_dyad (q u v : PhysicalHelicitySpinors.S) : dyad (q+u) v=dyad q v+dyad u v := by
  funext μ; fin_cases μ <;> simp [dyad,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
theorem scale_dyad (q u : PhysicalHelicitySpinors.S) (s : ℂ) : dyad (s • q) u=s • dyad q u := by
  funext μ; fin_cases μ <;> simp [dyad,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem slice_dyad (q u v : PhysicalHelicitySpinors.S) : slice q (dyad u v)=bracket q u • v := by
  funext i
  fin_cases i <;> simp [slice,dyad,bracket,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem slice_add (q : PhysicalHelicitySpinors.S) (A B : C4) : slice q (A+B)=slice q A+slice q B := by
  funext i; fin_cases i <;> simp [slice] <;> ring
theorem slice_scale (q : PhysicalHelicitySpinors.S) (A : C4) (b : ℂ) : slice q (b • A)=b • slice q A := by
  funext i; fin_cases i <;> simp [slice] <;> ring

theorem dot_slice (q v : PhysicalHelicitySpinors.S) (P : C4) :
    2*cdot (dyad q v) P=bracket v (slice q P) := by
  simp [cdot,dyad,bracket,slice,Matrix.cons_val_two,Matrix.cons_val_three]
  ring

theorem lift_add (p r : R4) : lift (p+r)=lift p+lift r := by ext; simp [lift]
theorem lift_sub (p r : R4) : lift (p-r)=lift p-lift r := by ext; simp [lift]
theorem lift_neg (p : R4) : lift (-p)= -lift p := by ext; simp [lift]

theorem cubic_transverse (p r : R4) (A B : C4)
    (hp : cdot A (lift p)=0) (hr : cdot B (lift r)=0) (hc : cdot A B=0) :
    cubic p r A B=(2*cdot A (lift r)) • B-(2*cdot B (lift p)) • A := by
  have h₁ : cdot A (lift (r-(-(p+r))))=2*cdot A (lift r)+cdot A (lift p) := by
    simp only [lift_sub,lift_neg,lift_add,cdot,Pi.sub_apply,Pi.neg_apply,Pi.add_apply]; ring
  have h₂ : cdot B (lift ((-(p+r))-p))= -(2*cdot B (lift p))-cdot B (lift r) := by
    simp only [lift_sub,lift_neg,lift_add,cdot,Pi.sub_apply,Pi.neg_apply,Pi.add_apply]; ring
  ext μ; simp only [cubic,h₁,h₂,hc,hp,hr,zero_mul,zero_add,add_zero,sub_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

/-- Includes the external negative-helicity seed: its left spinor equals
the reference, so its momentum has zero slice and its polarization is free. -/
theorem vertex (q u v : PhysicalHelicitySpinors.S) (p r : R4)
    (hp : bracket u (slice q (lift p))=0) (hr : bracket v (slice q (lift r))=0) :
    cubic p r (dyad q u) (dyad q v)=dyad q
      ((bracket u (slice q (lift r))) • v-(bracket v (slice q (lift p))) • u) := by
  have h₁ := dot_slice q u (lift p)
  have h₂ := dot_slice q v (lift r)
  rw [hp] at h₁; rw [hr] at h₂
  rw [cubic_transverse p r _ _ (by linear_combination h₁/2) (by linear_combination h₂/2)
    (by simp [dot_dyad]),dot_slice,dot_slice]
  simp only [sub_eq_add_neg,←neg_smul,dyad_add,dyad_scale]

theorem same_reference (q : PhysicalHelicitySpinors.S) (p r : R4) :
    let u := slice q (lift p)
    let v := slice q (lift r)
    cubic p r (dyad q u) (dyad q v)=bracket u v • dyad q (slice q (lift (p+r))) := by
  dsimp only
  rw [vertex _ _ _ _ _ (self _) (self _),alt (slice q (lift r)) (slice q (lift p)),
    neg_smul,sub_neg_eq_add,←smul_add,dyad_scale,lift_add,slice_add,add_comm (slice q (lift r))]

theorem seed (q R : PhysicalHelicitySpinors.S) (p r : R4) (hp : slice q (lift p)=0) :
    let v := slice q (lift r)
    cubic p r (dyad q R) (dyad q v)=bracket R v • dyad q v := by
  dsimp only; rw [vertex _ _ _ _ _ (by rw [hp,zero_right]) (self _),hp,zero_right,zero_smul,sub_zero,dyad_scale]

theorem contacts (q u v w : PhysicalHelicitySpinors.S) :
    first (dyad q u) (dyad q v) (dyad q w)=0 ∧ second (dyad q u) (dyad q v) (dyad q w)=0 ∧
      third (dyad q u) (dyad q v) (dyad q w)=0 := by
  constructor
  · funext i; simp [first,dot_dyad]
  constructor
  · funext i; simp [second,dot_dyad]
  · funext i; simp [third,dot_dyad]

end Color.MHVSpinorVertices
