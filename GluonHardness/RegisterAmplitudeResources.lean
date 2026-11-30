import GluonHardness.RegisterAmplitudeTensor

noncomputable section
namespace Color.RegisterAmplitudeTensor
open ColoredTransformTable ColoredArrayConvolution PhysicalRankArray RankTableStack
open RankArrayProgram SeparableTreeVertices ScalarArrayAmplitude

/-- Conservative field storage throughout the evaluation. Both real prepared
tables and their complex copies may coexist. The bound also permits retaining
every temporary field value from preparation, the output tensor, diagonal
weights, and the temporaries for every output contraction. -/
def fieldStorage {q n} (d : Legs q n) (old : Bank (Table ℂ q n)) (waves : Wave ℂ q n)
    (before : List Cmd) :=
  let N := (q+1)^n
  let env := load (changePrepared d waves) old
  (residentTables*N+2+((run env before []).length+1)*N+ColoredTableMachine.capacity q n) +
    (4*residentTables+6)*N + (4+4*(q+1))*n + RankPreparationWork.stored d + 3*readoutCost q n

private theorem storage_bound_nat (q n C T N A P O : ℕ) (hN : 1≤N)
    (hA : A≤(T+C+12)*(n+1)*N) (hP : P≤2000000*(n+1)*N) (hO : O≤(n+15)*N) :
    A+(4*T+6)*N+(4+4*(q+1))*n+P+3*O ≤
      (5*T+C+2000075+4*q)*(n+1)*N := by
  have hi : (4+4*(q+1))*n≤(4+4*(q+1))*n*N := Nat.le_mul_of_pos_right _ hN
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hA ((4*T+6)*N)) hi) hP)
    (Nat.mul_le_mul_left 3 hO)
  apply h.trans
  nlinarith [Nat.zero_le (T*n*N), Nat.zero_le (q*N), Nat.zero_le (n*N)]

def storageConstant (q : ℕ) := 5*residentTables+stageLimit+2000075+4*q

theorem storage_order {q n} (d : Legs q n) (old : Bank (Table ℂ q n)) (waves : Wave ℂ q n)
    {terms : Component → Term} (hs : ∀ o,(compile (terms o)).length≤stageLimit)
    (o : Component) (a b : List Cmd) (he : compile (terms o)=a++b) :
    fieldStorage d old waves a≤storageConstant q*(n+1)*(q+1)^n :=
  storage_bound_nat q n stageLimit residentTables _ _ _ _ (Nat.one_le_pow _ _ (by omega))
    (pass_storage (changePrepared d waves) old hs o a b he) (RankPreparationWork.stored_bound d) (readout_bound q n)

def stage (rank : Option ℕ) (o : Component) := match rank with
  | none => numeratorTerm o
  | some k => updateTerm o k

theorem stage_bounded (rank : Option ℕ) (o : Component) : (compile (stage rank o)).length≤stageLimit := by
  cases rank with
  | none => exact (Nat.le_add_right _ 8).trans (numerator_size o)
  | some k => exact update_size o k

private theorem cubic_resize (C q m : ℕ) : C*(m+1+1)^3*(q+1)^(m+1)≤
    (8*(q+1)*C)*(m+1)^3*(q+1)^m := by
  calc
    _ ≤ C*(2*(m+1))^3*(q+1)^(m+1) := by gcongr; omega
    _ = _ := by rw [pow_succ (q+1) m]; ring

private theorem linear_resize (C q m : ℕ) : C*(m+1+1)*(q+1)^(m+1)≤(2*(q+1)*C)*(m+1)*(q+1)^m := by
  calc
    _ ≤ C*(2*(m+1))*(q+1)^(m+1) := by gcongr; omega
    _ = _ := by rw [pow_succ (q+1) m]; ring

/-- Write the physical multiplicity as m+1, so that m counts non-root legs. -/
theorem nonroot_bounds {q m} (d : Legs q (m+1)) (waves : Wave ℂ q (m+1)) :
    arithmetic q (m+1) d ≤ (8*(q+1)*(1000000+12*32*stageLimit))*(m+1)^3*(q+1)^m ∧
    ∀ (old : Bank (Table ℂ q (m+1))) (rank : Option ℕ) (o : Component) (a b : List Cmd),
      compile (stage rank o)=a++b →
      fieldStorage d old waves a≤(2*(q+1)*storageConstant q)*(m+1)*(q+1)^m := by
  exact ⟨(arithmetic_order q (m+1) d).trans (cubic_resize _ q m),fun old rank o a b h =>
    (storage_order d old waves (stage_bounded rank) o a b h).trans (linear_resize _ q m)⟩

end Color.RegisterAmplitudeTensor
