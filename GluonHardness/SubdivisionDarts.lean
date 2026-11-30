import GluonHardness.VariableSubdivision
import GluonHardness.CoalitionRibbonTransport

/-! Exact subdivision dart splitting into old endpoints and new degree-two vertices. -/
noncomputable section
namespace VariableSubdivision
open Color.MedialNetwork

/-- The zero-side dart of the first segment and one-side dart of the last
segment are old endpoints; every other dart belongs to a new vertex. -/
def localDecompose (n : Nat) (d : Fin (n+1) × Fin 2) : Fin 2 ⊕ (Fin n × Fin 2) :=
  if d.2=0 then Fin.cases (.inl 0) (fun j => .inr (j,0)) d.1
  else Fin.lastCases (.inl 1) (fun j => .inr (j,1)) d.1

def localAssemble (n : Nat) : Fin 2 ⊕ (Fin n × Fin 2) → Fin (n+1) × Fin 2
  | .inl s => if s=0 then (0,0) else (Fin.last n,1)
  | .inr (j,s) => if s=0 then (j.succ,0) else (j.castSucc,1)

def localDartEquiv (n : Nat) : (Fin (n+1) × Fin 2) ≃ Fin 2 ⊕ (Fin n × Fin 2) where
  toFun := localDecompose n
  invFun := localAssemble n
  left_inv d := by
    rcases d with ⟨j,s⟩
    fin_cases s
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [localDecompose,localAssemble]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [localDecompose,localAssemble]
  right_inv d := by
    rcases d with s | ⟨j,s⟩ <;> fin_cases s <;> simp [localDecompose,localAssemble]

abbrev RawDart {e : Nat} (extra : Fin e → Nat) := Edges extra × Fin 2
abbrev InternalDart {e : Nat} (extra : Fin e → Nat) := (Σ i : Fin e,Fin (extra i)) × Fin 2

def decompose {e : Nat} (extra : Fin e → Nat) (d : RawDart extra) : Dart e ⊕ InternalDart extra :=
  match localDecompose (extra d.1.1) (d.1.2,d.2) with
  | .inl s => .inl (d.1.1,s)
  | .inr (j,s) => .inr (⟨d.1.1,j⟩,s)

def assembleDart {e : Nat} (extra : Fin e → Nat) : Dart e ⊕ InternalDart extra → RawDart extra
  | .inl (i,s) => let d := localAssemble (extra i) (.inl s); (⟨i,d.1⟩,d.2)
  | .inr (⟨i,j⟩,s) => let d := localAssemble (extra i) (.inr (j,s)); (⟨i,d.1⟩,d.2)

def dartDecomposition {e : Nat} (extra : Fin e → Nat) : RawDart extra ≃ Dart e ⊕ InternalDart extra where
  toFun := decompose extra
  invFun := assembleDart extra
  left_inv d := by
    rcases d with ⟨⟨i,j⟩,s⟩
    have h := (localDartEquiv (extra i)).symm_apply_apply (j,s)
    change localAssemble (extra i) (localDecompose (extra i) (j,s))=(j,s) at h
    dsimp only [decompose,assembleDart]
    cases hd : localDecompose (extra i) (j,s) with
    | inl t =>
      rw [hd] at h
      exact congrArg (fun d : Fin (extra i+1) × Fin 2 => ((⟨i,d.1⟩ : Edges extra),d.2)) h
    | inr t =>
      rcases t with ⟨k,t⟩
      rw [hd] at h
      exact congrArg (fun d : Fin (extra i+1) × Fin 2 => ((⟨i,d.1⟩ : Edges extra),d.2)) h
  right_inv d := by
    rcases d with ⟨i,s⟩ | ⟨⟨i,j⟩,s⟩
    · have h := (localDartEquiv (extra i)).apply_symm_apply (.inl s)
      change localDecompose (extra i) (localAssemble (extra i) (.inl s))=.inl s at h
      unfold assembleDart decompose
      simp only [h]
    · have h := (localDartEquiv (extra i)).apply_symm_apply (.inr (j,s))
      change localDecompose (extra i) (localAssemble (extra i) (.inr (j,s)))=.inr (j,s) at h
      unfold assembleDart decompose
      simp only [h]

#print axioms dartDecomposition
end VariableSubdivision
