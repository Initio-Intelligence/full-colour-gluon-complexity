import GluonHardness.MHVSpinorVertices

noncomputable section
namespace Color.MHVOrderedRecursion
open SpinorEikonal MHVPrefixTransport

/-- A block with k+1 positive-helicity legs beginning at b. -/
def factor (e x : ℕ → ℂ) (b : ℕ) : ℕ → ℂ
  | 0 => e b
  | k+1 => factor e x b k*e (b+k+1)/delta x (b+k)

theorem split_factor (e x : ℕ → ℂ) (b j t : ℕ) (h : delta x (b+j)≠0) :
    factor e x b j*factor e x (b+j+1) t=delta x (b+j)*factor e x b (j+1+t) := by
  induction t with
  | zero => simp only [Nat.add_zero,factor]; field_simp
  | succ t ih =>
    change factor e x b j*(factor e x (b+j+1) t*e (b+j+1+t+1)/delta x (b+j+1+t)) =
      delta x (b+j)*(factor e x b (j+1+t)*e (b+(j+1+t)+1)/delta x (b+(j+1+t)))
    rw [show b+(j+1+t)=b+j+1+t by omega]
    linear_combination (e (b+j+1+t+1)/delta x (b+j+1+t))*ih

def block (v : ℕ → S) (b k : ℕ) := V (fun i => v (b+i)) k

theorem block_append (v : ℕ → S) (b i j : ℕ) : block v b (i+j)=block v b i+block v (b+i) j := by
  unfold block V
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  simp [Nat.add_assoc]

theorem cut_bracket (v : ℕ → S) (b k j : ℕ) (hj : j<k) :
    bracket (block v b (j+1)) (block v (b+j+1) (k-j))=bracket (block v b (j+1)) (block v b (k+1)) := by
  rw [show k+1=(j+1)+(k-j) by omega,block_append v b (j+1) (k-j)]
  rw [add_right,self,zero_add,Nat.add_assoc b j 1]

def cross (v : ℕ → S) (b k j : ℕ) :=
  bracket (block v b (j+1)) (block v (b+j+1) (k-j))

/-- The closed all-plus current obeys the ordered cubic Feynman recursion
at each block, with the last propagator removed on the left. -/
theorem all_plus (e x : ℕ → ℂ) (v : ℕ → S) (b k : ℕ) (h : ∀ j<k,delta x (b+j)≠0) :
    mass 0 (fun i => x (b+i)) (fun i => v (b+i)) k * factor e x b k=
      ∑ j∈Finset.range k,cross v b k j * (factor e x b j*factor e x (b+j+1) (k-j-1)) := by
  let X := fun i => x (b+i)
  let Y := fun i => v (b+i)
  have ht := cuts (0:S) X Y (fun _ => 1) k
  change bracket (transport 0 X Y (fun _ => 1) k) _=_ at ht
  rw [mass_transport,zero_left,zero_add] at ht
  change mass 0 X Y k*_ = _
  rw [ht,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [split_factor _ _ _ _ _ (h j hj'),show j+1+(k-j-1)=k by omega,cross,cut_bracket _ _ _ _ hj']
  simp only [X,Y,delta,block,mul_one,Nat.add_assoc]; ring

/-- The second spinor in the one-minus current. This iterates over proper
prefixes only, so the final numerator is valid even when its mass vanishes. -/
def transported (a R : S) (x : ℕ → ℂ) (v : ℕ → S) : ℕ → S
  | 0 => R
  | k+1 =>
    let w := transported a R x v k
    w + (delta x k*(bracket w (V v (k+1))/mass a x v k)) • V v (k+1)
def ratio (a R : S) (x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) :=
  bracket (transported a R x v k) (V v (k+1))/mass a x v k

theorem transported_eq (a R : S) (x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) :
    transported a R x v k=transport R x v (ratio a R x v) k := by
  induction k with
  | zero => simp [transport,transported]
  | succ k ih => rw [transport_step,←ih]; rfl

def positive (e x : ℕ → ℂ) (b k : ℕ) := factor e x b k
def mixed (a R : S) (e x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) :=
  ratio a R x v k*positive e x 0 k
def amputated (a R : S) (e x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) :=
  bracket R (V v (k+1))*positive e x 0 k+
    ∑ j∈Finset.range k,cross v 0 k j*(mixed a R e x v j*positive e x (j+1) (k-j-1))

theorem numerator (a R : S) (e x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) (hx : ∀ j<k,delta x j≠0) :
    amputated a R e x v k=residue R x v (ratio a R x v) k*positive e x 0 k := by
  unfold amputated; rw [cuts,add_mul,Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [cross,cut_bracket _ _ _ _ hj',mixed,positive,positive,positive]
  rw [mul_assoc (ratio ..),show j+1=0+j+1 by omega,split_factor _ _ _ _ _ (by simpa using hx j hj')]
  simp only [Nat.zero_add,show j+1+(k-j-1)=k by omega,block]; ring

theorem one_minus (a R : S) (e x : ℕ → ℂ) (v : ℕ → S) (k : ℕ)
    (hx : ∀ j<k,delta x j≠0) (hm : mass a x v k≠0) :
    mass a x v k*mixed a R e x v k=amputated a R e x v k := by
  rw [numerator _ _ _ _ _ _ hx,mixed,ratio,transported_eq,residue]
  field_simp

theorem on_shell (a R : S) (e x : ℕ → ℂ) (v : ℕ → S) (k : ℕ) (xroot : ℂ)
    (hx : ∀ j<k,delta x j≠0) (hm : ∀ j<k,mass a x v j≠0)
    (hs : a+U x v (k+1)=xroot • V v (k+1)) (hne : xroot≠x k) :
    amputated a R e x v k=(bracket R a/(xroot-x k))*positive e x 0 k := by
  rw [numerator _ _ _ _ _ _ hx,MHVPrefixTransport.on_shell a R x v (ratio a R x v) k xroot _ hs hne]
  intro j hj
  change mass a x v j*(bracket (transported a R x v j) _/mass a x v j)=bracket (transport R x v (ratio a R x v) j) _
  rw [transported_eq]; field_simp [hm j hj]

end Color.MHVOrderedRecursion
