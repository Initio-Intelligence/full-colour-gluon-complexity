import GluonHardness.PermutationCycles

/-! Generic quotient transport for pairs of finite permutations. Extracted
unchanged from the source-port CoalitionRibbonTransport to keep combinatorial
source proofs independent of finite SU(3) tensor certificates. -/
noncomputable section
namespace CoalitionRibbonSplice

abbrev PairComponents {D : Type*} (σ τ : Equiv.Perm D) := Quot (fun x y => y=σ x ∨ y=τ x)
instance {D : Type*} [Finite D] (σ τ : Equiv.Perm D) : Fintype (PairComponents σ τ) := Fintype.ofFinite _
def pairMk {D : Type*} (σ τ : Equiv.Perm D) (d : D) : PairComponents σ τ := Quot.mk _ d

theorem pair_rotation {D : Type*} (σ τ : Equiv.Perm D) (d : D) :
    pairMk σ τ d=pairMk σ τ (σ d) := Quot.sound (Or.inl rfl)
theorem pair_edge {D : Type*} (σ τ : Equiv.Perm D) (d : D) :
    pairMk σ τ d=pairMk σ τ (τ d) := Quot.sound (Or.inr rfl)

theorem commute_inverse {D E : Type*} (e : D ≃ E) (f : Equiv.Perm D) (g : Equiv.Perm E)
    (h : ∀ d,e (f d)=g (e d)) (x : E) : e.symm (g x)=f (e.symm x) := by
  apply e.injective
  rw [Equiv.apply_symm_apply,h,Equiv.apply_symm_apply]

theorem commute_power {D E : Type*} (e : D ≃ E) (f : Equiv.Perm D) (g : Equiv.Perm E)
    (h : ∀ d,e (f d)=g (e d)) (k : Nat) (x : D) : e ((f^k) x)=(g^k) (e x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih,pow_succ',Equiv.Perm.mul_apply]

theorem sameCycle_transport {D E : Type*} [Finite D] [Finite E] (e : D ≃ E)
    (f : Equiv.Perm D) (g : Equiv.Perm E) (h : ∀ d,e (f d)=g (e d)) (x y : D) :
    f.SameCycle x y ↔ g.SameCycle (e x) (e y) := by
  constructor
  · intro hs
    obtain ⟨k,hk⟩ := hs.exists_nat_pow_eq
    have hp : (g^k) (e x)=e y := by rw [← commute_power e f g h,hk]
    have hh : g.SameCycle (e x) ((g^k) (e x)) := (Equiv.Perm.SameCycle.refl _ _).pow_right
    simpa only [hp] using hh
  · intro hs
    obtain ⟨k,hk⟩ := hs.exists_nat_pow_eq
    have hp : (f^k) x=y := by
      apply e.injective
      rw [commute_power e f g h,hk]
    have hh : f.SameCycle x ((f^k) x) := (Equiv.Perm.SameCycle.refl _ _).pow_right
    simpa only [hp] using hh

def cycleTransport {D E : Type*} [Finite D] [Finite E] (e : D ≃ E)
    (f : Equiv.Perm D) (g : Equiv.Perm E) (h : ∀ d,e (f d)=g (e d)) :
    Quotient (Equiv.Perm.SameCycle.setoid f) ≃ Quotient (Equiv.Perm.SameCycle.setoid g) where
  toFun := Quotient.map e (fun _ _ hs => (sameCycle_transport e f g h _ _).mp hs)
  invFun := Quotient.map e.symm (fun _ _ hs =>
    (sameCycle_transport e.symm g f (commute_inverse e f g h) _ _).mp hs)
  left_inv q := by induction q using Quotient.ind with | _ d => exact congrArg (Quotient.mk _) (e.symm_apply_apply d)
  right_inv q := by induction q using Quotient.ind with | _ d => exact congrArg (Quotient.mk _) (e.apply_symm_apply d)

def pairTransport {D E : Type*} (e : D ≃ E) (σ τ : Equiv.Perm D) (σ' τ' : Equiv.Perm E)
    (hσ : ∀ d,e (σ d)=σ' (e d)) (hτ : ∀ d,e (τ d)=τ' (e d)) :
    PairComponents σ τ ≃ PairComponents σ' τ' where
  toFun := Quot.lift (fun d => pairMk σ' τ' (e d)) (by
    intro x y h
    try dsimp only
    rcases h with rfl | rfl
    · rw [hσ]; exact pair_rotation _ _ _
    · rw [hτ]; exact pair_edge _ _ _)
  invFun := Quot.lift (fun d => pairMk σ τ (e.symm d)) (by
    intro x y h
    try dsimp only
    rcases h with rfl | rfl
    · rw [commute_inverse e σ σ' hσ]; exact pair_rotation _ _ _
    · rw [commute_inverse e τ τ' hτ]; exact pair_edge _ _ _)
  left_inv q := by induction q using Quot.ind with | mk d => exact congrArg (pairMk σ τ) (e.symm_apply_apply d)
  right_inv q := by induction q using Quot.ind with | mk d => exact congrArg (pairMk σ' τ') (e.apply_symm_apply d)

end CoalitionRibbonSplice
