import GluonHardness.PhysicalHelicitySpinors

noncomputable section
namespace Color.MHVPrefixTransport
open SpinorEikonal RealNullSpinors
abbrev S := RealNullSpinors.Spinor

theorem add_left (a b c : S) : bracket (a+b) c=bracket a c+bracket b c := by
  unfold bracket; simp only [Pi.add_apply]; ring
theorem add_right (a b c : S) : bracket a (b+c)=bracket a b+bracket a c := by
  unfold bracket; simp only [Pi.add_apply]; ring
theorem scale_left (t : ℂ) (a b : S) : bracket (t • a) b=t*bracket a b := by
  unfold bracket; simp only [Pi.smul_apply,smul_eq_mul]; ring
theorem scale_right (t : ℂ) (a b : S) : bracket a (t • b)=t*bracket a b := by
  unfold bracket; simp only [Pi.smul_apply,smul_eq_mul]; ring
theorem alt (a b : S) : bracket a b= -bracket b a := by unfold bracket; ring
@[simp] theorem self (a : S) : bracket a a=0 := by unfold bracket; ring
@[simp] theorem zero_left (a : S) : bracket (0:S) a=0 := by simp [bracket]
@[simp] theorem zero_right (a : S) : bracket a (0:S)=0 := by simp [bracket]

def V (v : ℕ → S) (k : ℕ) := ∑ i∈Finset.range k,v i
def U (x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) := ∑ i∈Finset.range k,x i • v i
def delta (x : ℕ → ℂ) (i : ℕ) := x i-x (i+1)

/-- State after the first positive-helicity leg and k further positive legs. -/
def transport (s : S) (x : ℕ → ℂ) (v : ℕ → S) (D : ℕ → ℂ) (k : ℕ) :=
  s + ∑ i∈Finset.range k,(delta x i * D i) • V v (i+1)

theorem transport_step (s : S) (x : ℕ → ℂ) (v : ℕ → S) (D : ℕ → ℂ) (k : ℕ) :
    transport s x v D (k+1)=transport s x v D k+(delta x k*D k) • V v (k+1) := by
  simp [transport,Finset.sum_range_succ,add_assoc]

theorem telescopes (a : S) (x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) :
    transport a x v (fun _ => 1) k=a+U x v (k+1)-x k • V v (k+1) := by
  induction k with
  | zero => simp [transport,U,V]
  | succ k ih =>
    rw [transport_step,ih]
    have hu : U x v (k+1+1)=U x v (k+1)+x (k+1) • v (k+1) := Finset.sum_range_succ _ _
    have hv : V v (k+1+1)=V v (k+1)+v (k+1) := Finset.sum_range_succ _ _
    rw [hu,hv]
    funext j; simp only [delta,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

def mass (a : S) (x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) := bracket (a+U x v (k+1)) (V v (k+1))
def residue (r : S) (x : ℕ → ℂ) (v : ℕ → S) (D : ℕ → ℂ) (k : ℕ) :=
  bracket (transport r x v D k) (V v (k+1))

theorem mass_transport (a : S) (x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) :
    bracket (transport a x v (fun _ => 1) k) (V v (k+1))=mass a x v k := by
  rw [telescopes]; unfold mass
  have h (A B : S) (z : ℂ) : bracket (A-z • B) B=bracket A B := by
    unfold bracket; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  apply h

theorem sum_left {α : Type*} (I : Finset α) (f : α → S) (v : S) :
    bracket (∑ i∈I,f i) v=∑ i∈I,bracket (f i) v := by
  classical
  induction I using Finset.induction_on <;> simp_all [add_left]

theorem cuts (r : S) (x : ℕ → ℂ) (v : ℕ → S) (D : ℕ → ℂ) (k : ℕ) :
    residue r x v D k=bracket r (V v (k+1))+
      ∑ i∈Finset.range k,delta x i*D i*bracket (V v (i+1)) (V v (k+1)) := by
  simp only [residue,transport,add_left,sum_left,scale_left]

/-- The normalized one-minus Berends-Giele recurrence preserves this determinant
at every proper prefix. No division by the final on-shell mass is performed. -/
theorem invariant (a r : S) (x : ℕ → ℂ) (v : ℕ → S) (D : ℕ → ℂ) (k : ℕ)
    (h : ∀ i<k,mass a x v i*D i=residue r x v D i) :
    bracket (transport r x v D k) (transport a x v (fun _ => 1) k)=bracket r a := by
  induction k with
  | zero => simp [transport]
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self _)
    rw [←mass_transport,residue] at hk
    rw [transport_step,transport_step,add_left,add_right,add_right,scale_left,scale_left,scale_right,scale_right,
      self,mul_zero,mul_zero,add_zero,mul_one,ih (fun i hi => h i (by omega)),
      alt (V v (k+1)) (transport a x v (fun _ => 1) k)]
    linear_combination -(delta x k)*hk

theorem on_shell (a r : S) (x : ℕ → ℂ) (v : ℕ → S) (D : ℕ → ℂ) (k : ℕ) (xroot : ℂ)
    (h : ∀ i<k,mass a x v i*D i=residue r x v D i)
    (hs : a+U x v (k+1)=xroot • V v (k+1)) (hne : xroot≠x k) :
    residue r x v D k=bracket r a/(xroot-x k) := by
  have ht : transport a x v (fun _ => 1) k=(xroot-x k) • V v (k+1) := by
    rw [telescopes,hs,sub_smul]
  have hh := invariant a r x v D k h
  rw [ht,scale_right] at hh
  apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
  simpa only [residue,mul_comm] using hh

end Color.MHVPrefixTransport
