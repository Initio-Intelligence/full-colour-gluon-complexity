import GluonHardness.CountingColorMixerLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact operator algebra for the normalized two-NOT-tile color mixer. -/
namespace CountingColorMixerTransfer
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

abbrev Pair (q : Nat) := Fin q × Fin q
abbrev Vector (q : Nat) := Pair q → Rat

def totalS {q : Nat} (f : Vector q) : Rat := ∑a : Fin q,f (a,a)
def column {q : Nat} (f : Vector q) (a : Fin q) : Rat :=
  ∑z : Fin q,if z≠a then f (z,a) else 0
def totalD {q : Nat} (f : Vector q) : Rat := ∑a : Fin q,column f a

def apply {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
  if p.1=p.2 then totalS f-f p else column f p.1

def kernel {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
  if p.1=p.2 then ((q : Rat)-1)*totalS f else totalD f

 theorem sum_ne {q : Nat} (g : Fin q → Rat) (a : Fin q) :
    (∑z : Fin q,if z≠a then g z else 0)=(∑z,g z)-g a := by
  have h : (∑z : Fin q,if z≠a then g z else 0)+g a=∑z,g z := by
    have he : (∑z : Fin q,if z=a then g z else 0)=g a := by simp
    rw [←he,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    by_cases hz : z=a <;> simp [hz]
  exact eq_sub_of_add_eq h

 theorem apply_sum {q : Nat} (f : Vector q) (p : Pair q) :
    apply f p=∑r : Pair q,(CountingColorMixerLocal.transition p.1 p.2 r.1 r.2 : Rat)*f r := by
  rcases p with ⟨a,b⟩
  rw [Fintype.sum_prod_type]
  by_cases hab : a=b
  · subst b
    have he (x y : Fin q) : CountingColorMixerLocal.transition a a x y=
        if y=x ∧ x≠a then 1 else 0 := by simp [CountingColorMixerLocal.transition,eq_comm]
    simp_rw [he]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,ite_and]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simpa [apply,totalS,ne_comm] using (sum_ne (fun z=>f (z,z)) a).symm
  · have he (x y : Fin q) : CountingColorMixerLocal.transition a b x y=
        if y=a ∧ x≠a then 1 else 0 := by simp [CountingColorMixerLocal.transition,hab]; aesop
    simp_rw [he]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,ite_and]
    simp [apply,hab,column]

 theorem totalS_apply {q : Nat} (f : Vector q) :
    totalS (apply f)=((q : Rat)-1)*totalS f := by
  simp only [totalS,apply,ite_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

 theorem column_apply {q : Nat} (f : Vector q) (a : Fin q) :
    column (apply f) a=totalD f-column f a := by
  unfold column
  have h (z : Fin q) : (if z≠a then apply f (z,a) else 0)=
      if z≠a then column f z else 0 := by
    by_cases hz : z=a <;> simp [hz,apply]
  simp_rw [h]
  exact sum_ne (column f) a

 theorem square_add {q : Nat} (f : Vector q) (p : Pair q) :
    apply (apply f) p+apply f p=kernel f p := by
  by_cases hp : p.1=p.2
  · rw [apply,ite_eq_left hp,totalS_apply,apply,ite_eq_left hp,kernel,ite_eq_left hp]
    ring
  · rw [apply,ite_eq_right hp,column_apply,apply,ite_eq_right hp,kernel,ite_eq_right hp]
    ring

 theorem apply_add {q : Nat} (f g : Vector q) (p : Pair q) :
    apply (fun x=>f x+g x) p=apply f p+apply g p := by
  simp only [apply_sum,mul_add,Finset.sum_add_distrib]

 theorem apply_smul {q : Nat} (c : Rat) (f : Vector q) (p : Pair q) :
    apply (fun x=>c*f x) p=c*apply f p := by
  simp only [apply_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

 theorem totalD_apply {q : Nat} (f : Vector q) :
    totalD (apply f)=((q : Rat)-1)*totalD f := by
  simp only [totalD,column_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

 theorem kernel_apply {q : Nat} (f : Vector q) (p : Pair q) :
    kernel (apply f) p=((q : Rat)-1)*kernel f p := by
  unfold kernel
  rw [totalS_apply,totalD_apply]
  split_ifs <;> ring

 theorem apply_kernel {q : Nat} (f : Vector q) (p : Pair q) :
    apply (kernel f) p=((q : Rat)-1)*kernel f p := by
  have he : kernel f=(fun x=>apply (apply f) x+apply f x) := funext (fun x=>(square_add f x).symm)
  conv_lhs => rw [he]
  rw [apply_add,square_add,kernel_apply]

 def project {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
   ((q : Rat)*((q : Rat)-1))⁻¹*kernel f p
 def residual {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
   ((q : Rat)-1)*project f p-apply f p

 theorem project_apply {q : Nat} (f : Vector q) (p : Pair q) :
    apply (project f) p=((q : Rat)-1)*project f p := by
  unfold project
  rw [apply_smul,apply_kernel]
  ring

 theorem kernel_eq_project {q : Nat} (hq : 2≤q) (f : Vector q) (p : Pair q) :
    kernel f p=(q : Rat)*((q : Rat)-1)*project f p := by
  have hn : (q : Rat)≠0 := by exact_mod_cast (show q≠0 by omega)
  have hl : (q : Rat)-1≠0 := by
    have hh : (2 : Rat)≤q := by exact_mod_cast hq
    linarith
  unfold project
  field_simp

 theorem residual_apply {q : Nat} (hq : 2≤q) (f : Vector q) (p : Pair q) :
    apply (residual f) p= -residual f p := by
  have hs := square_add f p
  rw [kernel_eq_project hq] at hs
  have he : residual f=(fun x=>((q : Rat)-1)*project f x+(-1)*apply f x) := by
    funext x
    unfold residual
    ring
  rw [he,apply_add,apply_smul,apply_smul,project_apply]
  dsimp only
  linarith

 def power {q : Nat} : Nat → Vector q → Vector q
   | 0,f => f
   | n+1,f => apply (power n f)

 theorem power_succ_formula {q : Nat} (hq : 2≤q) (f : Vector q) (n : Nat) (p : Pair q) :
    power (n+1) f p=((q : Rat)-1)^(n+1)*project f p+(-1 : Rat)^(n+1)*residual f p := by
  induction n generalizing p with
  | zero => simp [power,residual]
  | succ n ih =>
    have he : power (n+1) f=(fun x=>((q : Rat)-1)^(n+1)*project f x+(-1 : Rat)^(n+1)*residual f x) :=
      funext ih
    rw [power,he,apply_add,apply_smul,apply_smul,project_apply,residual_apply hq]
    rw [pow_succ,pow_succ]
    ring

 theorem power_even {q : Nat} (hq : 2≤q) (f : Vector q) (r : Nat) (hr : 1≤r) (p : Pair q) :
    power (2*r) f p=((q : Rat)-1)^(2*r)*project f p+residual f p := by
  have he : 2*r=(2*r-1)+1 := by omega
  rw [he,power_succ_formula hq,←he]
  simp

 theorem project_same {q : Nat} (hq : 2≤q) (f : Vector q) (a : Fin q) :
    project f (a,a)=totalS f/(q : Rat) := by
  have hn : (q : Rat)≠0 := by exact_mod_cast (show q≠0 by omega)
  have hl : (q : Rat)-1≠0 := by
    have hh : (2 : Rat)≤q := by exact_mod_cast hq
    linarith
  simp only [project,kernel,ite_true]
  field_simp

 theorem project_distinct {q : Nat} (f : Vector q) (p : Pair q) (hp : p.1≠p.2) :
    project f p=totalD f/((q : Rat)*((q : Rat)-1)) := by
  simp [project,kernel,hp,div_eq_mul_inv,mul_comm]

 noncomputable def fullApply {q : Nat} (f : Vector q) (p : Pair q) : Rat :=
    ∑r : Pair q,(CountingColorMixerLocal.doubleCount q p.1 p.2 r.1 r.2 : Rat)*f r

 theorem fullApply_eq {q : Nat} (hq : 2≤q) (f : Vector q) (p : Pair q) :
    fullApply f p=((q : Rat)-1)^2*apply f p := by
  unfold fullApply
  simp_rw [CountingColorMixerLocal.doubleCount_eq,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub (show 1≤q by omega),Nat.cast_one]
  rw [apply_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

 noncomputable def fullPower {q : Nat} : Nat → Vector q → Vector q
   | 0,f => f
   | n+1,f => fullApply (fullPower n f)

 theorem fullPower_eq {q : Nat} (hq : 2≤q) (f : Vector q) (n : Nat) (p : Pair q) :
    fullPower n f p=((q : Rat)-1)^(2*n)*power n f p := by
  induction n generalizing p with
  | zero => simp [fullPower,power]
  | succ n ih =>
    have he : fullPower n f=(fun x=>((q : Rat)-1)^(2*n)*power n f x) := funext ih
    rw [fullPower,he,fullApply_eq hq,apply_smul]
    simp only [power]
    have hn : 2*(n+1)=2+2*n := by omega
    rw [hn,pow_add]
    ring

 theorem fullPower_even {q : Nat} (hq : 2≤q) (f : Vector q) (r : Nat) (hr : 1≤r) (p : Pair q) :
    fullPower (2*r) f p=((q : Rat)-1)^(4*r)*
      (((q : Rat)-1)^(2*r)*project f p+residual f p) := by
  rw [fullPower_eq hq,power_even hq f r hr]
  congr 2
  omega

#print axioms fullPower_even
#print axioms power_even
#print axioms apply_sum
#print axioms square_add
end CountingColorMixerTransfer
