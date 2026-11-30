import GluonHardness.PhysicalPostfixMachine

namespace Color.PhysicalPostfixReadout
open Turing.MultiTapeTM PhysicalPostfixMachine DecoratedFactorStack DecoratedRadix
open ScalarFactorMachine ScalarProductField PhysicalScalarFactors FourGluonSeed
open BinaryScatteringPreparation InclusiveScalarMonomials StreamingScalarEvaluator

def accepted (q : Context) (r : ℕ) {n : ℕ} (x : Box n) : Option (List Args) := do
  let w ← unpack x
  program q r (w.map symbol)

theorem accepted_eq {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex)
    (r : Fin n) (x : Box n) : (accepted (context p h c) r x).map (List.map evaluate)=
      (DecoratedRadix.decode r c x).map (single p h c r) := by
  unfold accepted DecoratedRadix.decode
  cases hx : unpack x with
  | none => rfl
  | some w => exact correct p h c r w

def cell (q : Context) (r b : ℕ) {n : ℕ} (x y : Box n) : ℤ :=
  (accepted q r x).elim 0 fun xs => (accepted q r y).elim 0 fun ys =>
    ScalarProductMachine.rounded (b,xs++ys)

theorem cell_eq {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (b : ℕ)
    (x y : Box n) : cell (context p h c) r b x y =
      (DecoratedRadix.decode r c x).elim 0 (fun a => (DecoratedRadix.decode r c y).elim 0
        (fun d => integer p r b (h,c,a,d))) := by
  have ha := accepted_eq p h c r x
  have hb := accepted_eq p h c r y
  unfold cell
  cases hx : accepted (context p h c) r x <;> cases hd : DecoratedRadix.decode r c x <;>
    simp only [hx,hd,Option.map_some,Option.map_none,Option.some.injEq,Option.elim_none,Option.elim_some] at ha ⊢ <;>
    try contradiction <;> try rfl
  cases hy : accepted (context p h c) r y <;> cases he : DecoratedRadix.decode r c y <;>
    simp only [hy,he,Option.map_some,Option.map_none,Option.some.injEq,Option.elim_none,Option.elim_some] at hb ⊢ <;>
    try contradiction <;> try rfl
  simp only [ScalarProductMachine.rounded,ScalarProductMachine.jobs,List.map_append,ha,hb,integer,scalar]

theorem all_cells {n} (p : Momenta) (h : Fin n → Fin 2) (c : Fin n → ColorIndex) (r : Fin n) (b : ℕ) :
    (∑ x : Box n,∑ y : Box n,cell (context p h c) r b x y)=∑ a : Term r,∑ d : Term r,integer p r b (h,c,a,d) := by
  simp_rw [cell_eq]
  calc
    _ = ∑ x : Box n,(DecoratedRadix.decode r c x).elim 0 (fun a => ∑ d : Term r,integer p r b (h,c,a,d)) := by
      apply Finset.sum_congr rfl; intro x _
      cases hx : DecoratedRadix.decode r c x with
      | none => simp
      | some a => simp only [Option.elim_some]; exact DecoratedRadix.sum r c _
    _ = _ := DecoratedRadix.sum r c _

theorem agrees {n} (p : Momenta) (r : Fin n) (b : ℕ) :
    (∑ h : Fin n → Fin 2,∑ c : Fin n → ColorIndex,∑ x : Box n,∑ y : Box n,cell (context p h c) r b x y)=run p r b := by
  rw [run_eq]
  conv_rhs => simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro c _
  exact all_cells p h c r b

end Color.PhysicalPostfixReadout
