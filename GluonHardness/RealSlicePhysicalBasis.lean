import GluonHardness.RealSliceChannelUnits
import GluonHardness.PhysicalCurrentMetric

/-! Explicit real temporal physical polarization pairs for the literal stereographic directions. -/
noncomputable section
namespace Color.RealSlicePhysicalBasis
open FourGluonSeed RealDirectionGeneric
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def basis (z : ℂ) (a : Fin 2) : R4 :=
  let D := 1+z.re^2+z.im^2
  if a=0 then ![0,(1-z.re^2+z.im^2)/D,(-2*z.re*z.im)/D,(-2*z.re)/D]
  else ![0,(-2*z.re*z.im)/D,(1+z.re^2-z.im^2)/D,(-2*z.im)/D]

theorem energy_pos (z : ℂ) : 0<1+z.re^2+z.im^2 := by positivity

theorem basis_time (z : ℂ) (a : Fin 2) : basis z a 0=0 := by
  fin_cases a <;> simp [basis]

theorem basis_transverse (z : ℂ) (a : Fin 2) : dot (realDirection z) (basis z a)=0 := by
  fin_cases a <;> simp [dot,realDirection,basis] <;> ring

theorem basis_orthonormal (z : ℂ) (a b : Fin 2) :
    dot (basis z a) (basis z b)=-(if a=b then 1 else 0) := by
  have h := ne_of_gt (energy_pos z)
  fin_cases a <;> fin_cases b <;> simp [dot,basis] <;> field_simp <;> ring

def softBasis (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (m : ℕ) :
    Fin m → Fin 2 → R4 := fun i => basis (RealSliceGeneric.coordinates parentZ parentW u s m (softLabel m i))

theorem softBasis_transverse (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (m : ℕ) :
    ∀ i a, dot (RealSliceChannelUnits.softDirections parentZ parentW u s m i)
      (softBasis parentZ parentW u s m i a)=0 :=
  fun i a => basis_transverse (RealSliceGeneric.coordinates parentZ parentW u s m (softLabel m i)) a

theorem softBasis_orthonormal (parentZ parentW : ∀ k : ℕ, Fin 4 ⊕ Fin k) (u s : ℂ) (m : ℕ) :
    ∀ i a b, dot (softBasis parentZ parentW u s m i a)
      (softBasis parentZ parentW u s m i b)=-(if a=b then 1 else 0) :=
  fun i a b => basis_orthonormal (RealSliceGeneric.coordinates parentZ parentW u s m (softLabel m i)) a b

#print axioms basis_transverse
#print axioms basis_orthonormal
end Color.RealSlicePhysicalBasis
