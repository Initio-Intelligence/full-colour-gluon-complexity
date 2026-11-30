import GluonHardness.PhysicalRankRegisterMachine
import GluonHardness.RankPreparationWork
import GluonHardness.ComplexArrayAmplitude

/-! Materialize the complex amplitude tensor from one shared bank. The lists
enumerate external assignments exactly once. A supplied real diagonal weight
can be applied to every squared magnitude in the same pass. -/
noncomputable section
namespace Color.RegisterAmplitudeTensor
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution SeparableTreeVertices
open RankArrayProgram PhysicalRankArray ScalarArrayAmplitude InclusiveArrayAmplitude RankTableStack
open ComplexArrayAmplitude TreeComplexAmplitude
variable {q n : ℕ}

def assignments (q : ℕ) : (n : ℕ) → List (Fin n → Fin q)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange q).flatMap (fun i => (assignments q n).map (Fin.cons i))

theorem count (q n : ℕ) : (assignments q n).length=q^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [assignments,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

private theorem flat_sum {I A : Type*} [AddCommMonoid A] (l : List I) (f : I → List A) :
    (l.flatMap f).sum=(l.map (fun i => (f i).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem enum_sum {A : Type*} [AddCommMonoid A] (q n : ℕ) (f : (Fin n → Fin q) → A) :
    ((assignments q n).map f).sum=∑ a,f a := by
  induction n with
  | zero => simp [assignments,Fintype.sum_unique,Subsingleton.elim (α:=Fin 0 → Fin q) default Fin.elim0]
  | succ n ih =>
    rw [assignments,List.map_flatMap,flat_sum]
    rw [←(Fin.consEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp f,Fintype.sum_prod_type]
    simp [List.map_map,Function.comp_def,ih,←List.ofFn_eq_map,List.sum_ofFn]

def changePrepared (d : Legs q n) (w : Wave ℂ q n) : Data ℂ q n :=
  let a := (RankPreparationWork.prepare d).result
  { weights := {
      left := fun o i j => changeTable Complex.ofRealHom (a.weights.left o i j)
      right := fun o i j => changeTable Complex.ofRealHom (a.weights.right o i j)
      four := fun o i j k => changeTable Complex.ofRealHom (a.weights.four o i j k) }
    half := a.half
    sixth := a.sixth
    propagator := changeTable Complex.ofRealHom a.propagator
    singleton := make fun o => tabulate q n fun x => external d w x o }

theorem prepared_eq (d : Legs q n) (w : Wave ℂ q n) : changePrepared d w=program Complex.ofRealHom d w := by
  simp only [changePrepared,RankPreparationWork.prepare_exact]; rfl

def element (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (b : Bank (Table ℂ q n)) (a : Fin n → Fin q) :=
  let eps := w r (some (a r))
  let J := fun i => read n (get b (d.color r (some (a r)),i)) (rootWord r a)
  phase n * (eps 0*J 0-eps 1*J 1-eps 2*J 2-eps 3*J 3)

def entries (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) :=
  let b := rootBank (changePrepared d w) (n-3)
  (assignments q n).map (fun a => (a,element d w r b a))

theorem tensor (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (hn : 3≤n) :
    entries d w r=(assignments q n).map (fun a =>
      (a,complexAmplitude d.p (fun i => w i (some (a i))) (fun i => d.color i (some (a i))) r)) := by
  simp only [entries,prepared_eq,root_bank]
  exact List.map_congr_left (fun a _ => congrArg (Prod.mk a) (scalar_complex d w hn r a))

def diagonal (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (weight : (Fin n → Fin q) → ℝ) :=
  ((entries d w r).map fun z => weight z.1*Complex.normSq z.2).sum

theorem diagonal_exact (d : Legs q n) (w : Wave ℂ q n) (r : Fin n) (weight : (Fin n → Fin q) → ℝ)
    (hn : 3≤n) : diagonal d w r weight=∑ a,weight a*Complex.normSq
      (complexAmplitude d.p (fun i => w i (some (a i))) (fun i => d.color i (some (a i))) r) := by
  rw [diagonal,tensor _ _ _ hn,List.map_map]; exact enum_sum ..

/-- Even recomputing the common phase by successive multiplication per entry
uses at most n+1 gates. The root dot, phase multiplication, two real squares,
one addition, the diagonal weight and its accumulation use at most 14 more. -/
def readoutCost (q n : ℕ) := (assignments q n).length*(n+15)
def arithmetic (q n : ℕ) (d : Legs q n) :=
  (RankPreparationWork.prepare d).operations+totalWork q n (n-3)+readoutCost q n

theorem readout_bound (q n : ℕ) : readoutCost q n ≤ (n+15)*(q+1)^n := by
  rw [readoutCost,count,Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ q) _)

private theorem arithmetic_bound (q n C P B O : ℕ)
    (hp : P=((8*n+8)+32^3*(2*(4*n+8)))*(q+1)^n)
    (hb : B≤(n-3+1)*(32*C*(12*(n+1)^2*(q+1)^n)))
    (hr : O≤(n+15)*(q+1)^n) : P+B+O≤(1000000+12*32*C)*(n+1)^3*(q+1)^n := by
  subst P
  have h₁ : n-3+1≤n+1 := by omega
  have h₂ : n+1≤(n+1)^3 := by nlinarith
  have coeff : (8*n+8)+32^3*(2*(4*n+8))+(n+15)≤1000000*(n+1)^3 := by
    exact (show (8*n+8)+32^3*(2*(4*n+8))+(n+15)≤1000000*(n+1) by omega).trans (Nat.mul_le_mul_left _ h₂)
  have H := Nat.add_le_add (Nat.add_le_add_left (hb.trans (Nat.mul_le_mul_right _ h₁))
    (((8*n+8)+32^3*(2*(4*n+8)))*(q+1)^n)) hr
  apply H.trans
  calc
    _ = (((8*n+8)+32^3*(2*(4*n+8))+(n+15))+(12*32*C)*(n+1)^3)*(q+1)^n := by ring
    _ ≤ (1000000*(n+1)^3+(12*32*C)*(n+1)^3)*(q+1)^n := by gcongr
    _ = _ := by ring

theorem arithmetic_order (q n : ℕ) (d : Legs q n) :
    arithmetic q n d ≤ (1000000+12*32*stageLimit)*(n+1)^3*(q+1)^n :=
  arithmetic_bound q n stageLimit _ _ _ (RankPreparationWork.prepare_work d) (total_work q n _) (readout_bound q n)

end Color.RegisterAmplitudeTensor
