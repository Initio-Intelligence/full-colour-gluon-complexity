import GluonHardness.ColoredArrayConvolution

/-! Execute the dense transforms on wires carrying their exact value, the largest
absolute value in their dependency history, and their arithmetic depth. -/
noncomputable section
namespace TransformGateBounds
open ColoredTransformTable ColoredArrayConvolution
variable {m q : ℕ}

structure Wire where
  value : ℝ
  peak : ℝ
  depth : ℕ

def literal (x : ℝ) : Wire := ⟨x,|x|,0⟩
def gate (f : ℝ → ℝ → ℝ) (a b : Wire) : Wire :=
  let v := f a.value b.value
  ⟨v,max |v| (max a.peak b.peak),max a.depth b.depth+1⟩
instance : Zero Wire := ⟨literal 0⟩
instance : Add Wire := ⟨gate (·+·)⟩
instance : Sub Wire := ⟨gate (·-·)⟩
instance : Mul Wire := ⟨gate (·*·)⟩

def Bounded (B : ℝ) (d : ℕ) (a : Wire) := |a.value|≤B ∧ a.peak≤B ∧ a.depth≤d
def TableBound (B : ℝ) (d : ℕ) (a : Table Wire q m) := ∀ x,Bounded B d (read m a x)

theorem mono {B C : ℝ} {d e : ℕ} {a : Wire} (h : Bounded B d a)
    (hB : B≤C) (hd : d≤e) : Bounded C e a := ⟨h.1.trans hB,h.2.1.trans hB,h.2.2.trans hd⟩

private theorem gate_bound {B C M : ℝ} {d : ℕ} {a b : Wire}
    (f : ℝ → ℝ → ℝ) (ha : Bounded B d a) (hb : Bounded C d b)
    (hB : B≤M) (hC : C≤M) (hf : |f a.value b.value|≤M) : Bounded M (d+1) (gate f a b) :=
  ⟨hf,max_le hf (max_le (ha.2.1.trans hB) (hb.2.1.trans hC)),by
    change max a.depth b.depth+1≤d+1; exact Nat.add_le_add_right (max_le ha.2.2 hb.2.2) 1⟩

theorem add_bound {B C : ℝ} {d : ℕ} {a b : Wire}
    (ha : Bounded B d a) (hb : Bounded C d b) : Bounded (B+C) (d+1) (a+b) := by
  have hB := (abs_nonneg _).trans ha.1
  have hC := (abs_nonneg _).trans hb.1
  exact gate_bound _ ha hb (by linarith) (by linarith) ((abs_add_le ..).trans (add_le_add ha.1 hb.1))

theorem sub_bound {B C : ℝ} {d : ℕ} {a b : Wire}
    (ha : Bounded B d a) (hb : Bounded C d b) : Bounded (B+C) (d+1) (a-b) := by
  have hB := (abs_nonneg _).trans ha.1
  have hC := (abs_nonneg _).trans hb.1
  exact gate_bound _ ha hb (by linarith) (by linarith) ((abs_sub ..).trans (add_le_add ha.1 hb.1))

theorem mul_bound {B C : ℝ} {d : ℕ} {a b : Wire}
    (hB : 1≤B) (hC : 1≤C) (ha : Bounded B d a) (hb : Bounded C d b) :
    Bounded (B*C) (d+1) (a*b) := by
  apply gate_bound _ ha hb (le_mul_of_one_le_right (by linarith) hC)
    (le_mul_of_one_le_left (by linarith) hB)
  exact (abs_mul ..).le.trans (mul_le_mul ha.1 hb.1 (abs_nonneg _) (by linarith))

private theorem parts {B : ℝ} {d : ℕ} {a : Table Wire q (m+1)} (ha : TableBound B d a) :
    TableBound B d a.1 ∧ ∀ i,TableBound B d (a.2.get i) := by
  constructor
  · intro x; simpa [ColoredTransformTable.read] using ha (Fin.cons none x)
  · intro i x; simpa [ColoredTransformTable.read] using ha (Fin.cons (some i) x)

private theorem combine {B : ℝ} {d : ℕ} {a : Table Wire q (m+1)}
    (hz : TableBound B d a.1) (hh : ∀ i,TableBound B d (a.2.get i)) : TableBound B d a := by
  intro x
  obtain ⟨⟨b,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (m+1) => Option (Fin q))).surjective x
  change Bounded _ _ (read (m+1) a (Fin.cons b y))
  cases b with
  | none => simpa [ColoredTransformTable.read] using hz y
  | some i => simpa [ColoredTransformTable.read] using hh i y

theorem zbranch {R : Type} [Add R] (a : Table R q (m+1)) (i : Fin q) :
    ((zeta (m+1) a).result.2.get i) =
      (zip (·+·) m (zeta m (a.2.get i)).result (zeta m a.1).result).result := by
  change (((a.2.map _).map Run.result)[i.val]) = _
  simp [Vector.get]

theorem ibranch {R : Type} [Sub R] (a : Table R q (m+1)) (i : Fin q) :
    ((invert (m+1) a).result.2.get i) =
      (invert m (zip (·-·) m (a.2.get i) a.1).result).result := by
  change (((a.2.map _).map Run.result)[i.val]) = _
  simp [Vector.get]

theorem zeta_bound (m : ℕ) (a : Table Wire q m) (B : ℝ) (d : ℕ) (ha : TableBound B d a)
    (hB : 0≤B) : TableBound (2^m*B) (d+m) (zeta m a).result := by
  induction m generalizing B d with
  | zero => simpa [zeta] using ha
  | succ m ih =>
    obtain ⟨hz,hh⟩ := parts ha
    have h₀ := ih a.1 B d hz hB
    apply combine
    · intro x
      apply mono (h₀ x) _ (by omega)
      rw [pow_succ]; nlinarith [show 0≤(2:ℝ)^m*B by positivity]
    · intro i x
      rw [zbranch,read_zip]
      have h := add_bound (ih _ B d (hh i) hB x) (h₀ x)
      convert h using 1 <;> ring

theorem inverse_bound (m : ℕ) (a : Table Wire q m) (B : ℝ) (d : ℕ) (ha : TableBound B d a)
    (hB : 0≤B) : TableBound (2^m*B) (d+m) (invert m a).result := by
  induction m generalizing B d with
  | zero => simpa [invert] using ha
  | succ m ih =>
    obtain ⟨hz,hh⟩ := parts ha
    apply combine
    · intro x
      apply mono (ih _ B d hz hB x) _ (by omega)
      rw [pow_succ]; nlinarith [show 0≤(2:ℝ)^m*B by positivity]
    · intro i
      rw [ibranch]
      have hs : TableBound (B+B) (d+1) (zip (·-·) m (a.2.get i) a.1).result := by
        intro x
        rw [read_zip]
        exact sub_bound (hh i x) (hz x)
      have h := ih _ (B+B) (d+1) hs (by linarith)
      convert h using 1 <;> ring

private theorem zero_bounded {B : ℝ} {d : ℕ} (hB : 0≤B) : Bounded B d (0 : Wire) := by
  change |(0 : ℝ)|≤B ∧ |(0 : ℝ)|≤B ∧ 0≤d
  simp [hB]

@[local simp] private theorem getElem_eq {A : Type} {n : ℕ} (v : Vector A n) (i : Fin n) :
    v.get i = v[i.val] := rfl

theorem ranks_bound (a : Table Wire q m) {B : ℝ} {d : ℕ} (ha : TableBound B d a) (hB : 0≤B)
    (k : Fin (m+1)) : TableBound (2^m*B) (d+m) ((ranks a).get k).result := by
  unfold ranks
  simp only [getElem_eq,Vector.getElem_ofFn]
  apply zeta_bound _ _ _ _ _ hB
  intro x
  rw [read_tabulate]
  split
  · exact ha x
  · exact zero_bounded hB

theorem products_bound (a b : RankedTables Wire q m) {B C : ℝ} {d : ℕ}
    (ha : ∀ k,TableBound B d (a.get k).result) (hb : ∀ k,TableBound C d (b.get k).result)
    (hB : 1≤B) (hC : 1≤C) (k n : ℕ) :
    TableBound (n*(B*C)) (d+1+n) (products a b k n).result := by
  induction n with
  | zero =>
    intro x
    simp only [products,read_tabulate,Nat.cast_zero,zero_mul]
    exact zero_bounded (le_refl _)
  | succ n ih =>
    intro x
    simp only [products,read_zip]
    rw [show ((n+1 : ℕ):ℝ)*(B*C)=(n:ℝ)*(B*C)+B*C by push_cast; ring]
    apply add_bound (ih x)
    apply mono (mul_bound hB hC (ha _ x) (hb _ x)) (le_refl _)
    omega

/-- This estimate includes every materialized output rank, even at words where
the final degree selection discards its value. Each peak includes the product
fold, every coordinate pass and its operands. -/
theorem all_ranks_bound (a b : Table Wire q m) {B : ℝ} {d : ℕ} (hB : 1≤B)
    (ha : TableBound B d a) (hb : TableBound B d b) (k : Fin (m+1)) :
    TableBound (2^m*((m+1 : ℕ) : ℝ)*(2^m*B)^2) (d+3*m+2)
      (unrank (ranks a) (ranks b) k).result := by
  have hZ : (1 : ℝ)≤2^m*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  have hp := products_bound _ _ (ranks_bound a ha (by linarith)) (ranks_bound b hb (by linarith))
    hZ hZ k.val (k.val+1)
  have hz := inverse_bound m _ _ _ hp (by positivity)
  intro x
  apply mono (hz x)
  · have hk : ((k.val+1 : ℕ) : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    calc
      _ ≤ 2^m*(((m+1 : ℕ) : ℝ)*((2^m*B)*(2^m*B))) := by gcongr
      _ = _ := by ring
  · have := k.isLt; omega

theorem convolution_bound (a b : Table Wire q m) {B : ℝ} {d : ℕ} (hB : 1≤B)
    (ha : TableBound B d a) (hb : TableBound B d b) :
    TableBound (2^m*((m+1 : ℕ) : ℝ)*(2^m*B)^2) (d+3*m+2) (convolution a b).result := by
  intro x
  simp only [convolution,read_tabulate,getElem_eq,Vector.getElem_ofFn]
  exact all_ranks_bound a b hB ha hb _ x
end TransformGateBounds
