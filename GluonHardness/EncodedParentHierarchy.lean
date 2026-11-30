import GluonHardness.EncodedParentCoordinates
import GluonHardness.AngularHierarchy

/-! Exact interpretation of finite parent lists as the actual angular hierarchy. -/
namespace EncodedParentHierarchy
open Polynomial

def parentList (parent : ∀ k, Fin 4 ⊕ Fin k) (n : ℕ) : List ℕ :=
  List.ofFn (fun k : Fin n => (finSumFinEquiv (parent k)).val)

def hardNat {R : Type*} [Zero R] (hard : Fin 4 → R) (a : ℕ) : R :=
  if ha : a<4 then hard ⟨a,ha⟩ else 0

noncomputable def native {R : Type*} [CommRing R] (hard : Fin 4 → R) (parent : ∀ k,Fin 4 ⊕ Fin k)
    (x : R) (a : ℕ) : R :=
  if ha : a<4 then hard ⟨a,ha⟩ else
    (AngularHierarchy.softCoordinate hard parent (a-4)).eval x

 theorem step_parent (parent : ∀ k,Fin 4 ⊕ Fin k) (n k : ℕ) (hk : k<n) :
    EncodedParentCoordinates.step (parentList parent n) (4+k) =
      (finSumFinEquiv (parent k)).val := by
  have hval := (finSumFinEquiv (parent k)).isLt
  simp [EncodedParentCoordinates.step,parentList,show ¬4+k<4 by omega,hk]
  omega

 theorem native_parent {R : Type*} [CommRing R] (hard : Fin 4 → R)
    (parent : ∀ k,Fin 4 ⊕ Fin k) (x : R) (k : ℕ) :
    native hard parent x (finSumFinEquiv (parent k)).val =
      (match parent k with
        | .inl h => Polynomial.C (hard h)
        | .inr j => AngularHierarchy.softCoordinate hard parent j.val).eval x := by
  cases he : parent k with
  | inl h => simp [native]
  | inr j => simp [native,show ¬4+j.val<4 by omega]

 theorem reference_native {R : Type*} [CommRing R] (hard : Fin 4 → R)
    (parent : ∀ k,Fin 4 ⊕ Fin k) (x : R) (n a : ℕ) (ha : a<4+n) :
    EncodedParentCoordinates.reference (parentList parent n) (hardNat hard) x a =
      native hard parent x a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hsmall : a<4
    · rw [EncodedParentCoordinates.reference,if_pos hsmall]
      simp [hardNat,native,hsmall]
    · let k := a-4
      have hak : a=4+k := by dsimp [k]; omega
      have hk : k<n := by omega
      rw [EncodedParentCoordinates.reference,if_neg hsmall,hak,step_parent parent n k hk]
      rw [ih _ (by have := (finSumFinEquiv (parent k)).isLt; omega) (by have := (finSumFinEquiv (parent k)).isLt; omega),
        native_parent]
      simp only [native,show ¬4+k<4 by omega,Nat.add_sub_cancel_left]
      rw [AngularHierarchy.softCoordinate,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X]
      rw [show 4+k-3=k+1 by omega]
      simp
      cases parent k <;> rfl

 theorem expanded_native {R : Type*} [CommRing R] (hard : Fin 4 → R)
    (parent : ∀ k,Fin 4 ⊕ Fin k) (x : R) (n a : ℕ) (ha : a<4+n) :
    EncodedParentCoordinates.expanded (parentList parent n) (hardNat hard) x a a =
      native hard parent x a := by
  rw [EncodedParentCoordinates.expanded_eq_reference _ _ _ _ _ (le_refl _)]
  exact reference_native hard parent x n a ha

#print axioms step_parent
#print axioms reference_native
#print axioms expanded_native
end EncodedParentHierarchy
