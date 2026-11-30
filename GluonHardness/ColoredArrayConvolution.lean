import GluonHardness.ColoredTransformTable

/-! Scalar rank arrays for the colored disjoint convolution. Polynomial
identities specify each coefficient, while the evaluator itself uses only
scalar arrays, sums, products, and the executable transforms. -/
namespace ColoredArrayConvolution
open ColoredRankedConvolution
open ColoredTransformTable hiding zeta
open scoped BigOperators
variable {q m : ℕ} {R : Type} [CommRing R]
abbrev Word (q m : ℕ) := Fin m → Option (Fin q)

@[local simp] private theorem get_eq {B : Type*} {n : ℕ} (v : Vector B n) (i : Fin n) :
    v.get i = v[i.val] := rfl

def tabulate {B : Type} (q : ℕ) : (m : ℕ) → (Word q m → B) → Table B q m
  | 0, f => f Fin.elim0
  | m+1, f => (tabulate q m (fun x => f (Fin.cons none x)),
    Vector.ofFn fun j => tabulate q m (fun x => f (Fin.cons (some j) x)))

@[simp] theorem read_tabulate {B : Type} (f : Word q m → B) (x : Word q m) :
    read m (tabulate q m f) x = f x := by
  induction m with
  | zero => exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))).surjective x
    change read (m+1) (tabulate q (m+1) f) (Fin.cons b t) = f (Fin.cons b t)
    cases b <;> simp [ColoredTransformTable.read,tabulate,ih]

private theorem restrict_support (x : Word q m) : restrict x (support x) = x := by
  funext i
  by_cases h : x i=none <;> simp [restrict,support,h]

private theorem support_restrict (x : Word q m) {z : Finset (Fin m)} (hz : z ⊆ support x) :
    support (restrict x z) = z := by
  ext i
  by_cases h : i∈z
  · have k := hz h; simpa [restrict,support,h] using k
  · simp [restrict,support,h]

private theorem restrict_twice (x : Word q m) {a z : Finset (Fin m)} (h : a ⊆ z) :
    restrict (restrict x z) a = restrict x a := by
  funext i
  by_cases ha : i∈a
  · simp [restrict,ha,h ha]
  · simp [restrict,ha]

private theorem lower_as_subsets (x : Word q m) (f : Word q m → R) :
    lowerSum x f = ∑ a ∈ (support x).powerset, f (restrict x a) := by
  classical
  unfold lowerSum
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun y => below y x) (by simp) f,
    Finset.sum_subtype _ (p := fun a => a⊆support x) (by simp) (fun a => f (restrict x a))]
  exact ((intervalEquiv x).symm.sum_comp (fun y => f y.val)).symm

private theorem lower_on_interval (x : Word q m) (f : Word q m → R) {z : Finset (Fin m)}
    (hz : z ⊆ support x) :
    lowerSum (restrict x z) f = zeta (fun a => f (restrict x a)) z := by
  classical
  rw [lower_as_subsets, support_restrict x hz]
  unfold zeta
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ ?_
  · ext a; simp
  · intro a ha
    rw [restrict_twice x (Finset.mem_filter.mp ha).2]

theorem read_invert (a : Table R q m) (x : Word q m) :
    read m (invert m a).result x =
      mobius (fun z => read m a (restrict x z)) (support x) := by
  let f := read m (invert m a).result
  have h (z : Finset (Fin m)) (hz : z ⊆ support x) :
      read m a (restrict x z) = zeta (fun t => f (restrict x t)) z := by
    conv_lhs => rw [← zeta_invert m a]
    rw [read_zeta, lower_on_interval x _ hz]
  calc
    _ = f (restrict x (support x)) := by rw [restrict_support]
    _ = mobius (zeta (fun t => f (restrict x t))) (support x) := (mobius_zeta (fun t => f (restrict x t)) (support x)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (fun t => (-1 : R)^u.card*t) (h _ Finset.sdiff_subset).symm

open Polynomial
open scoped Polynomial

/-- Materialize one transform for each rank, sharing the result across all products. -/
def ranks {S : Type} [Zero S] [Add S] (a : Table S q m) : Vector (Run (Table S q m)) (m+1) :=
  Vector.ofFn fun k => ColoredTransformTable.zeta m (tabulate q m fun x =>
    if (support x).card = k.val then read m a x else 0)

private def index (m k : ℕ) : Fin (m+1) := ⟨k % (m+1), Nat.mod_lt _ (by omega)⟩

private noncomputable def rankPoly (a : Table R q m) (x : Word q m) (z : Finset (Fin m)) : R[X] :=
  zeta (graded fun s => read m a (restrict x s)) z

private theorem read_rank (a : Table R q m) (x : Word q m) {z : Finset (Fin m)}
    (hz : z ⊆ support x) (k : ℕ) (hk : k ≤ m) :
    read m ((ranks a).get (index m k)).result (restrict x z) =
      (rankPoly a x z).coeff k := by
  simp only [ranks, get_eq, Vector.getElem_ofFn, read_zeta]
  rw [lower_on_interval x _ hz]
  unfold rankPoly zeta
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ⊆ z
  · simp [hs,support_restrict x (hs.trans hz),graded,coeff_monomial,index,
      Nat.mod_eq_of_lt (show k<m+1 by omega)]
  · simp [hs]

abbrev RankedTables (R : Type) (q m : ℕ) := Vector (Run (Table R q m)) (m+1)

/-- Accumulate the first n summands of the degree-k product on all words. -/
def products {S : Type} [Zero S] [Add S] [Mul S] (a b : RankedTables S q m) (k : ℕ) : ℕ → Run (Table S q m)
  | 0 => ⟨tabulate q m fun _ => 0, 0⟩
  | i+1 =>
    let prev := products a b k i
    let p := zip (·*·) m (a.get (index m i)).result (b.get (index m (k-i))).result
    let total := zip (·+·) m prev.result p.result
    ⟨total.result, prev.operations+p.operations+total.operations⟩

theorem products_operations (a b : RankedTables R q m) (k n : ℕ) :
    (products a b k n).operations = 2*n*(q+1)^m := by
  induction n with
  | zero => simp [products]
  | succ n ih => simp [products, ih, zip_operations]; ring

private theorem read_products (a b : RankedTables R q m) (k n : ℕ) (x : Word q m) :
    read m (products a b k n).result x = ∑ i ∈ Finset.range n,
      read m (a.get (index m i)).result x * read m (b.get (index m (k-i))).result x := by
  induction n with
  | zero => simp [products]
  | succ n ih => simp [products, read_zip, ih, Finset.sum_range_succ]

def unrank {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (a b : RankedTables S q m) (k : Fin (m+1)) : Run (Table S q m) :=
  let p := products a b k.val (k.val+1)
  let inv := invert m p.result
  ⟨inv.result,p.operations+inv.operations⟩

private theorem product_coeff (a b : Table R q m) (x : Word q m)
    {z : Finset (Fin m)} (hz : z ⊆ support x) (k : Fin (m+1)) :
    read m (products (ranks a) (ranks b) k.val (k.val+1)).result (restrict x z) =
      (rankPoly a x z * rankPoly b x z).coeff k.val := by
  rw [read_products, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [read_rank _ _ hz _ (show i ≤ m by omega),
    read_rank _ _ hz _ (show k.val-i ≤ m by omega)]

private theorem read_unrank (a b : Table R q m) (x : Word q m) (k : Fin (m+1)) :
    read m (unrank (ranks a) (ranks b) k).result x =
      (mobius (fun z => rankPoly a x z * rankPoly b x z) (support x)).coeff k.val := by
  unfold unrank
  rw [read_invert]
  unfold mobius
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  rw [product_coeff a b x Finset.sdiff_subset k]
  rw [show (-1 : R[X]) ^ u.card = C ((-1 : R)^u.card) by simp]
  rw [coeff_C_mul]

private def rankIndex (x : Word q m) : Fin (m+1) :=
  ⟨(support x).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (support x))⟩

/-- The evaluator keeps dense scalar rank arrays and selects one entry per output word. -/
def convolution {S : Type} [Zero S] [Add S] [Mul S] [Sub S] (a b : Table S q m) : Run (Table S q m) :=
  let A := ranks a
  let B := ranks b
  let out := Vector.ofFn (unrank A B)
  ⟨tabulate q m (fun x => read m (out.get (rankIndex x)).result x),
    (∑ i : Fin (m+1), (A.get i).operations) + (∑ i : Fin (m+1), (B.get i).operations) +
      ∑ i : Fin (m+1), (out.get i).operations⟩

theorem convolution_correct (a b : Table R q m) (x : Word q m) :
    read m (convolution a b).result x = ∑ s ∈ (support x).powerset,
      read m a (restrict x s) * read m b (restrict x (support x \ s)) := by
  simp only [convolution,read_tabulate,get_eq,Vector.getElem_ofFn,read_unrank]
  exact colored_disjoint _ _ x

theorem convolution_operations (a b : Table R q m) :
    (convolution a b).operations ≤ 5*(m+1)^2*(q+1)^m := by
  have hc : cost q m ≤ m*(q+1)^m := by
    cases m with
    | zero => simp [cost]
    | succ m =>
      rw [cost_succ,pow_succ]
      nlinarith [Nat.le_add_right q 1, Nat.zero_le ((q+1)^m)]
  have hf (i : Fin (m+1)) : 2*(i.val+1)*(q+1)^m + cost q m ≤
      2*(m+1)*(q+1)^m + cost q m := by gcongr; omega
  simp only [convolution,ranks, get_eq,Vector.getElem_ofFn,zeta_operations,
    unrank,products_operations,invert_operations,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m+1)))) (fun i _ => hf i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  calc
    _ ≤ (m+1)*cost q m + (m+1)*cost q m + (m+1)*(2*(m+1)*(q+1)^m+cost q m) := by omega
    _ ≤ (m+1)*(m*(q+1)^m) + (m+1)*(m*(q+1)^m) + (m+1)*(2*(m+1)*(q+1)^m+m*(q+1)^m) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (m*(q+1)^m),Nat.zero_le ((q+1)^m)]

#print axioms convolution_correct
#print axioms convolution_operations

end ColoredArrayConvolution
