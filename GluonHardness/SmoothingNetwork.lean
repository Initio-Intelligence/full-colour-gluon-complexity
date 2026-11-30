import GluonHardness.GadgetSelection
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

noncomputable section
namespace Color.SmoothingNetwork

/-- The two actual Kronecker-delta pairings I and U at a four-port site. -/
def pairing (b : Bool) (p : Fin 2) : Fin 4 × Fin 4 :=
  if b then (if p = 0 then (0,1) else (2,3))
  else (if p = 0 then (0,2) else (1,3))

def LocalCondition (b : Bool) (a : Fin 4 → Fin 8) : Prop :=
  ∀ p : Fin 2, a (pairing b p).1 = a (pairing b p).2

def smoothingTensor (b : Bool) : TensorNetwork.LocalTensor ℝ := by
  classical
  exact fun a => if LocalCondition b a then 1 else 0

def weight (b : Bool) : ℝ := if b then -1/8 else 1

theorem hardTensor_smoothing (a : Fin 4 → Fin 8) :
    TensorNetwork.ofCurried GadgetSelection.hardTensor a =
      ∑ b : Bool, weight b * smoothingTensor b a := by
  classical
  rw [TensorNetwork.ofCurried, GadgetSelection.hardTensor_apply]
  simp [weight, smoothingTensor, LocalCondition, pairing, Fin.forall_fin_two]
  split_ifs <;> ring

def GoodColoring {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool)
    (χ : Fin e → Fin 8) : Prop := ∀ v, LocalCondition (σ v) (N.localColors χ v)

def coloringCount {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (GoodColoring N σ)).card

theorem smoothing_evaluation_count {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) :
    N.evaluateAt (fun v => smoothingTensor (σ v)) = (coloringCount N σ : ℝ) := by
  classical
  unfold TensorNetwork.evaluateAt smoothingTensor
  simp_rw [Fintype.prod_boole]
  unfold coloringCount GoodColoring
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro χ _
  split_ifs <;> rfl

/-- Expanding the actual I-U/8 tensor yields its full two-smoothing state sum. -/
theorem smoothing_state_sum {m e : ℕ} (N : TensorNetwork m e) :
    N.evaluate (TensorNetwork.ofCurried GadgetSelection.hardTensor) =
      ∑ σ : Fin m → Bool, (∏ v : Fin m, weight (σ v)) * (coloringCount N σ : ℝ) := by
  classical
  unfold TensorNetwork.evaluate TensorNetwork.evaluateAt
  simp_rw [hardTensor_smoothing, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  exact smoothing_evaluation_count N σ

#print axioms hardTensor_smoothing
#print axioms smoothing_evaluation_count
#print axioms smoothing_state_sum

/-- The actual equalities imposed on edge colors by a choice of smoothings. -/
def wireRelation {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool)
    (x y : Fin e) : Prop :=
  ∃ v : Fin m, ∃ p : Fin 2,
    N.port v (pairing (σ v) p).1 = x ∧ N.port v (pairing (σ v) p).2 = y

theorem goodColoring_iff_respects {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool)
    (χ : Fin e → Fin 8) :
    GoodColoring N σ χ ↔ ∀ x y, wireRelation N σ x y → χ x = χ y := by
  constructor
  · intro h x y ⟨v,p,hx,hy⟩
    subst x
    subst y
    exact h v p
  · intro h v p
    exact h _ _ ⟨v,p,rfl,rfl⟩

/-- Components of the actual smoothing equalities, including isolated edge variables. -/
abbrev Components {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) :=
  Quot (wireRelation N σ)

instance {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) :
    Fintype (Components N σ) := Fintype.ofFinite _

def componentCount {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) : ℕ :=
  Fintype.card (Components N σ)

/-- Consistent edge colorings are exactly arbitrary colors on smoothing components. -/
def coloringEquiv {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) :
    {χ : Fin e → Fin 8 // GoodColoring N σ χ} ≃ (Components N σ → Fin 8) where
  toFun χ := Quot.lift χ.val ((goodColoring_iff_respects N σ χ.val).mp χ.property)
  invFun f := ⟨fun x => f (Quot.mk _ x), (goodColoring_iff_respects N σ _).mpr
    (fun _ _ h => congrArg f (Quot.sound h))⟩
  left_inv χ := by apply Subtype.ext; funext x; rfl
  right_inv f := by
    funext q
    induction q using Quot.ind with
    | mk x => rfl

theorem coloringCount_eq_power {m e : ℕ} (N : TensorNetwork m e) (σ : Fin m → Bool) :
    coloringCount N σ = 8^(componentCount N σ) := by
  classical
  calc
    _ = Fintype.card {χ : Fin e → Fin 8 // GoodColoring N σ χ} := by
      simp [coloringCount, Fintype.card_subtype]
    _ = Fintype.card (Components N σ → Fin 8) := Fintype.card_congr (coloringEquiv N σ)
    _ = _ := by simp [componentCount]

/-- The full component-count state sum, without an assumed loop-count identity. -/
theorem component_state_sum {m e : ℕ} (N : TensorNetwork m e) :
    N.evaluate (TensorNetwork.ofCurried GadgetSelection.hardTensor) =
      ∑ σ : Fin m → Bool, (∏ v : Fin m, weight (σ v)) * (8 : ℝ)^(componentCount N σ) := by
  rw [smoothing_state_sum]
  simp only [coloringCount_eq_power, Nat.cast_pow, Nat.cast_ofNat]

#print axioms coloringEquiv
#print axioms coloringCount_eq_power
#print axioms component_state_sum

def cupCount {m : ℕ} (σ : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun v => σ v = true).card

theorem smoothing_weight_product {m : ℕ} (σ : Fin m → Bool) :
    (∏ v : Fin m, weight (σ v)) = (-1/8 : ℝ)^(cupCount σ) := by
  classical
  simp [weight, cupCount, Finset.prod_ite, div_pow]

theorem component_state_sum_explicit {m e : ℕ} (N : TensorNetwork m e) :
    N.evaluate (TensorNetwork.ofCurried GadgetSelection.hardTensor) =
      ∑ σ : Fin m → Bool, (-1/8 : ℝ)^(cupCount σ) * (8 : ℝ)^(componentCount N σ) := by
  rw [component_state_sum]
  simp only [smoothing_weight_product]

#print axioms component_state_sum_explicit
end Color.SmoothingNetwork
