import GluonHardness.OrderedArrayCuts
import GluonHardness.SeparableTreeVertices

/-! Executable scalar-array program for one rank of the ordered tree recursion.
Inputs are dense component arrays and precomputed vertex coefficients. -/
namespace Color.VertexArrayProgram
open ColoredTransformTable ColoredArrayConvolution SeparableTreeVertices
variable {R : Type} [CommRing R] {q m : ℕ}
abbrev ArrayRun (R : Type) (q m : ℕ) := Run (Table R q m)

def input (x : Table R q m) : ArrayRun R q m := ⟨x,0⟩
def point (f : R → R → R) (x y : ArrayRun R q m) : ArrayRun R q m :=
  let z := zip f m x.result y.result
  ⟨z.result,x.operations+y.operations+z.operations⟩

def convolve {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (x y : ArrayRun S q m) : ArrayRun S q m :=
  let z := convolution x.result y.result
  ⟨z.result,x.operations+y.operations+z.operations⟩

def addAll {S : Type} [Zero S] [Add S] : List (ArrayRun S q m) → ArrayRun S q m
  | [] => input (tabulate q m fun _ => 0)
  | a :: l => point (·+·) a (addAll l)

def sigma {S : Type} [Zero S] [Add S] (f : Component → ArrayRun S q m) : ArrayRun S q m :=
  addAll (List.ofFn fun a : Fin 8 => addAll (List.ofFn fun μ : Fin 4 => f (a,μ)))

@[simp] theorem read_point (f : R → R → R) (x y : ArrayRun R q m) (s : Word q m) :
    read m (point f x y).result s = f (read m x.result s) (read m y.result s) := read_zip ..

private theorem read_addAll (l : List (ArrayRun R q m)) (s : Word q m) :
    read m (addAll l).result s = (l.map (fun a => read m a.result s)).sum := by
  induction l with
  | nil => simp [addAll,input]
  | cons a l ih => simp [addAll,ih]

@[simp] theorem read_sigma (f : Component → ArrayRun R q m) (s : Word q m) :
    read m (sigma f).result s = ∑ i : Component, read m (f i).result s := by
  simp only [sigma,read_addAll,List.map_ofFn,List.sum_ofFn,Fintype.sum_prod_type,Function.comp_apply]

theorem addAll_operations (l : List (ArrayRun R q m)) {k : ℕ}
    (h : ∀ a ∈ l, a.operations ≤ k) : (addAll l).operations ≤ l.length*(k+(q+1)^m) := by
  induction l with
  | nil => simp [addAll,input]
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun t ht => h t (by simp [ht]))
    simp only [addAll,point,zip_operations,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem sigma_operations (f : Component → ArrayRun R q m) {k : ℕ}
    (h : ∀ i,(f i).operations ≤ k) : (sigma f).operations ≤ 32*k+40*(q+1)^m := by
  have inner (a : Fin 8) : (addAll (List.ofFn fun μ : Fin 4 => f (a,μ))).operations ≤
      4*(k+(q+1)^m) := by
    simpa only [List.length_ofFn] using addAll_operations (List.ofFn fun μ : Fin 4 => f (a,μ))
      (k := k) (by simp only [List.mem_ofFn]; rintro t ⟨i,rfl⟩; exact h _)
  unfold sigma
  have bound := addAll_operations (List.ofFn fun a : Fin 8 =>
    addAll (List.ofFn fun μ : Fin 4 => f (a,μ))) (k := 4*(k+(q+1)^m))
    (by simp only [List.mem_ofFn]; rintro t ⟨a,rfl⟩; exact inner a)
  simp only [List.length_ofFn] at bound
  omega

structure Coefficients (R : Type) (q m : ℕ) where
  left : Component → Component → Component → Table R q m
  right : Component → Component → Component → Table R q m
  four : Component → Component → Component → Component → Table R q m

def cubic {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (w : Coefficients S q m) (J : Component → Table S q m) (o : Component) : ArrayRun S q m :=
  sigma fun i => sigma fun j => point (·+·)
    (convolve (point (·*·) (input (w.left o i j)) (input (J i))) (input (J j)))
    (convolve (input (J i)) (point (·*·) (input (w.right o i j)) (input (J j))))

def quartic {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (w : Coefficients S q m) (J : Component → Table S q m) (o : Component) : ArrayRun S q m :=
  sigma fun i => sigma fun j => sigma fun k => point (·*·) (input (w.four o i j k))
    (convolve (convolve (input (J i)) (input (J j))) (input (J k)))

theorem point_operations (f : R → R → R) (x y : ArrayRun R q m) :
    (point f x y).operations = x.operations+y.operations+(q+1)^m := by
  simp [point,zip_operations]

theorem convolve_operations (x y : ArrayRun R q m) :
    (convolve x y).operations ≤ x.operations+y.operations+5*(m+1)^2*(q+1)^m :=
  Nat.add_le_add_left (convolution_operations ..) _

theorem cubic_operations (w : Coefficients R q m) (J : Component → Table R q m) (o : Component) :
    (cubic w J o).operations ≤ 16000*(m+1)^2*(q+1)^m := by
  let N := (q+1)^m
  let K := (m+1)^2*N
  have hn : N≤K := Nat.le_mul_of_pos_left _ (by positivity)
  have h (i j : Component) := convolve_operations
    (point (·*·) (input (w.left o i j)) (input (J i))) (input (J j))
  have h' (i j : Component) := convolve_operations (input (J i))
    (point (·*·) (input (w.right o i j)) (input (J j)))
  simp only [point_operations,input,Nat.zero_add,Nat.add_zero] at h h'
  have hj (i : Component) := sigma_operations (k := 13*K)
    (fun j => point (·+·)
      (convolve (point (·*·) (input (w.left o i j)) (input (J i))) (input (J j)))
      (convolve (input (J i)) (point (·*·) (input (w.right o i j)) (input (J j)))))
    (by intro j; rw [point_operations]; have := h i j; have := h' i j
        dsimp only [N,K,input] at *; simp only [Nat.mul_assoc] at *; omega)
  exact (sigma_operations _ hj).trans (by dsimp only [N,K,input] at *; simp only [Nat.mul_assoc] at *; omega)

theorem quartic_operations (w : Coefficients R q m) (J : Component → Table R q m) (o : Component) :
    (quartic w J o).operations ≤ 410000*(m+1)^2*(q+1)^m := by
  let N := (q+1)^m
  let K := (m+1)^2*N
  have hn : N≤K := Nat.le_mul_of_pos_left _ (by positivity)
  have bound (i j k : Component) : (point (·*·) (input (w.four o i j k))
      (convolve (convolve (input (J i)) (input (J j))) (input (J k)))).operations ≤ 11*K := by
    have h₁ := convolve_operations (input (J i)) (input (J j))
    have h₂ := convolve_operations (convolve (input (J i)) (input (J j))) (input (J k))
    rw [point_operations]
    simp only [input,Nat.zero_add,Nat.add_zero] at *
    dsimp only [N,K] at *
    simp only [Nat.mul_assoc] at *
    omega
  exact (sigma_operations _ (fun i => sigma_operations _ (fun j => sigma_operations _ (bound i j)))).trans
    (by dsimp only [N,K,input] at *; simp only [Nat.mul_assoc] at *; omega)

end Color.VertexArrayProgram
