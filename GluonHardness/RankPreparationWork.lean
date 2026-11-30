import GluonHardness.PreparedRankCoefficients

namespace Color.RankPreparationWork
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution SeparableTreeVertices
open VertexArrayProgram RankArrayProgram PhysicalRankArray PreparedRankCoefficients FourGluonSeed
noncomputable section
structure Scalar where
  result : ℝ
  operations : ℕ
  stored : ℕ
  bound : stored≤2*operations+1

def leaf (a : ℝ) : Scalar := ⟨a,0,1,by decide⟩
def binary (f : ℝ → ℝ → ℝ) (a b : Scalar) : Scalar :=
  ⟨f a.result b.result,a.operations+b.operations+1,a.stored+b.stored+1,by
    have := a.bound; have := b.bound; omega⟩
def inv (a : Scalar) : Scalar := ⟨a.result⁻¹,a.operations+1,a.stored+1,by have := a.bound; omega⟩
def add := binary (·+·)
def mul := binary (·*·)
def sub := binary (·-·)
def total (s : List Scalar) : Scalar := s.foldr add (leaf 0)

theorem total_value (s : List Scalar) : (total s).result=(s.map Scalar.result).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => change a.result+(total s).result=_; simp [ih]

theorem total_work (s : List Scalar) : (total s).operations=(s.map Scalar.operations).sum+s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change a.operations+(total s).operations+1=_
    rw [ih]; simp; omega

def moment {n : ℕ} (p : Fin n → R4) (s : Finset (Fin n)) (u : Fin 4) :=
  total ((List.finRange n).map fun i => leaf (if i∈s then p i u else 0))

@[simp] theorem moment_value {n} (p : Fin n → R4) (s u) : (moment p s u).result=subsetSum p s u := by
  simp [moment,total_value,subsetSum,leaf,Function.comp_def]

@[simp] theorem moment_work {n} (p : Fin n → R4) (s u) : (moment p s u).operations=n := by
  simp [moment,total_work,leaf,Function.comp_def]

def coefficient (o i j : Component) (p : Fin 4 → Scalar) :=
  total (List.ofFn fun u => mul (p u) (leaf (leftWeight o i j (unit u))))

theorem coefficient_value (o i j : Component) (p : Fin 4 → Scalar) :
    (coefficient o i j p).result=form o i j (fun u => (p u).result) := by
  simp [coefficient,total_value,form,List.sum_ofFn,mul,binary,leaf,Fin.sum_univ_succ]

theorem coefficient_work (o i j : Component) {n} (p : Fin n → R4) (s) :
    (coefficient o i j (moment p s)).operations=4*n+8 := by
  simp [coefficient,total_work,mul,binary,leaf,List.sum_ofFn]; ring

def reciprocal (p : Fin 4 → Scalar) :=
  let sq := fun i => mul (p i) (p i)
  inv (sub (sub (sub (sq 0) (sq 1)) (sq 2)) (sq 3))

theorem reciprocal_value (p : Fin 4 → Scalar) :
    (reciprocal p).result=(dot (fun i => (p i).result) (fun i => (p i).result))⁻¹ := rfl

theorem reciprocal_work {n} (p : Fin n → R4) (s) : (reciprocal (moment p s)).operations=8*n+8 := by
  simp [reciprocal,sub,mul,binary,inv]; ring

def tableRun {q n} (f : Word q n → Scalar) : ArrayRun ℝ q n :=
  ⟨tabulate q n (fun x => (f x).result),∑ x,(f x).operations⟩

def weightRun {q n} (o i j : Component) (p : Fin n → R4) : ArrayRun ℝ q n :=
  tableRun fun x => coefficient o i j (moment p (support x))

def propRun {q n} (p : Fin n → R4) : ArrayRun ℝ q n :=
  tableRun fun x => reciprocal (moment p (support x))

def prepare {q n} (d : Legs q n) : Run (Data ℝ q n) :=
  let w := fun o i j => weightRun (q:=q) o i j d.p
  let pr := propRun (q:=q) d.p
  ⟨{(prepared d) with
      weights := { left := fun o i j => (w o i j).result, right := fun o i j => (w o j i).result,
                   four := (prepared d).weights.four },
      propagator := pr.result },
    pr.operations+∑ o : Component,∑ i : Component,∑ j : Component,((w o i j).operations+(w o j i).operations)⟩

theorem prepare_exact {q n} (d : Legs q n) : (prepare d).result=data d := by
  rw [←agrees]
  simp [prepare,prepared,weightRun,propRun,tableRun,coefficient_value,reciprocal_value]

theorem prepare_work {q n} (d : Legs q n) :
    (prepare d).operations=((8*n+8)+32^3*(2*(4*n+8)))*(q+1)^n := by
  have hw (o i j : Component) : (weightRun (q:=q) o i j d.p).operations=(4*n+8)*(q+1)^n := by
    simp [weightRun,tableRun,coefficient_work,Word,Fintype.card_fun,Nat.mul_comm]
  have hp : (propRun (q:=q) d.p).operations=(8*n+8)*(q+1)^n := by
    simp [propRun,tableRun,reciprocal_work,Word,Fintype.card_fun,Nat.mul_comm]
  simp [prepare,hw,hp,Component]; ring

end
noncomputable section

/-- Count even discarded scalar inputs and gate results as resident throughout
preparation. This dominates the live storage for a sequential pass. -/
def gridStorage {q n} (f : Word q n → Scalar) := ∑ x,(f x).stored

theorem grid_bound {q n} (f : Word q n → Scalar) {K : ℕ} (h : ∀ x,(f x).operations≤K) :
    gridStorage f ≤ (2*K+1)*(q+1)^n := by
  have h' (x) : (f x).stored≤2*K+1 := (f x).bound.trans (by have := h x; omega)
  simpa [gridStorage,Word,Fintype.card_fun,Nat.mul_comm] using
    Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h' x)

def stored {q n} (d : Legs q n) :=
  let coeff := fun o i j => gridStorage (q:=q) (fun x => coefficient o i j (moment d.p (support x)))
  gridStorage (q:=q) (fun x => reciprocal (moment d.p (support x)))+
    ∑ o : Component,∑ i : Component,∑ j : Component,(coeff o i j+coeff o j i)

theorem stored_bound {q n} (d : Legs q n) : stored d≤2000000*(n+1)*(q+1)^n := by
  let N := (q+1)^n
  have hc (o i j : Component) : gridStorage (q:=q) (fun x => coefficient o i j (moment d.p (support x)))≤
      (2*(4*n+8)+1)*N := grid_bound _ (fun _ => (coefficient_work ..).le)
  have hp : gridStorage (q:=q) (fun x => reciprocal (moment d.p (support x)))≤
      (2*(8*n+8)+1)*N := grid_bound _ (fun _ => (reciprocal_work ..).le)
  calc
    stored d ≤ (2*(8*n+8)+1)*N + ∑ _o : Component,∑ _i : Component,∑ _j : Component,
        ((2*(4*n+8)+1)*N+(2*(4*n+8)+1)*N) := by
      apply Nat.add_le_add hp
      apply Finset.sum_le_sum; intro o _
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      exact Nat.add_le_add (hc o i j) (hc o j i)
    _ = ((2*(8*n+8)+1)+32^3*(2*(2*(4*n+8)+1)))*N := by simp [Component]; ring
    _ ≤ _ := by apply Nat.mul_le_mul_right; omega

end

end Color.RankPreparationWork
