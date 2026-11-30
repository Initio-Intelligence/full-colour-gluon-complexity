import GluonHardness.BinaryScatteringPreparation

namespace Color.BinaryScatteringPreparation
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
set_option maxHeartbeats 1500000

def frameEntry (p : Momenta) (i a j : ℕ) : Fraction :=
  let dir := fun k => mulFraction (item p i k) (invert (item p i 0))
  let x := dir 1
  let y := dir 2
  let z := dir 3
  let d := invert (subFraction (1,1) z)
  let term := fun u v => mulFraction (mulFraction u v) d
  let diag := fun u => subFraction (1,1) (term u u)
  let off := negative (term x y)
  let v : Four := if isOne z then
      (if a=0 then (((0,1),(1,1)),((0,1),(0,1))) else (((0,1),(0,1)),((1,1),(0,1))))
    else if a=0 then (((0,1),diag x),(off,x)) else (((0,1),off),(diag y,y))
  component v j

private theorem frame_formula (p : RationalMomentumHeight.Q4) (a : Fin 2) :
    RationalPolarizationFrame.frame p a =
    let x := p 1/p 0
    let y := p 2/p 0
    let z := p 3/p 0
    if z=1 then (if a=0 then ![0,1,0,0] else ![0,0,1,0])
    else if a=0 then ![0,1-x*x/(1-z),-x*y/(1-z),x]
    else ![0,-x*y/(1-z),1-y*y/(1-z),y] := rfl

theorem frameEntry_correct {n} (p : Fin n → RationalMomentumHeight.Q4) (i : Fin n) (a : Fin 2) (j : Fin 4) :
    Rep (frameEntry (encoded p) i a j) (RationalPolarizationFrame.frame (p i) a j) := by
  let dir (k : Fin 4) := mulFraction (item (encoded p) i k) (invert (item (encoded p) i 0))
  have hdir (k : Fin 4) : Rep (dir k) (p i k / p i 0) := by
    simpa [dir,div_eq_mul_inv] using (item_encoded p i k).times (item_encoded p i 0).inverse
  let d := invert (subFraction (1,1) (dir 3))
  have hd : Rep d (1-p i 3/p i 0)⁻¹ := (rep_one.minus (hdir 3)).inverse
  have ht (u v : Fin 4) := ((hdir u).times (hdir v)).times hd
  have hdiag (k : Fin 4) := rep_one.minus (ht k k)
  have hoff := (ht 1 2).neg
  rw [frame_formula]
  by_cases hz : p i 3/p i 0=1
  · have hz' := (hdir 3).one_test.mpr hz
    fin_cases a <;> fin_cases j <;>
      simp [frameEntry,component,hz,show isOne (mulFraction (item (encoded p) i 3) (invert (item (encoded p) i 0)))=true from hz'] <;>
      first | exact rep_zero | exact rep_one
  · have hz' : isOne (dir 3)=false := Bool.eq_false_iff.mpr (fun h => hz ((hdir 3).one_test.mp h))
    change isOne (mulFraction (item (encoded p) i 3) (invert (item (encoded p) i 0)))=false at hz'
    fin_cases a <;> fin_cases j <;>
      simp [frameEntry,hz,hz',component] <;>
      first | exact rep_zero | exact rep_one | exact hdir 1 | exact hdir 2 |
        simpa [dir,d,div_eq_mul_inv,neg_mul] using hoff |
        simpa [dir,d,div_eq_mul_inv] using hdiag 1 | simpa [dir,d,div_eq_mul_inv] using hdiag 2

end Color.BinaryScatteringPreparation
