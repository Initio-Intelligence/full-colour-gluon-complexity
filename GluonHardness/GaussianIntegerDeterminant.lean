import GluonHardness.GaussianInterpolationRuntime
import Complexity.Computability.Circuit.Rational.Runtime.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Exact Gaussian-integer determinant on binary Turing inputs. Integer
determinants at 0 through n interpolate the real polynomial pencil at i. -/
namespace GaussianIntegerDeterminant
open Turing.MultiTapeTM Polynomial Matrix Cslib
open Cslib.Circuits.Rational
open SourceCountingReduction.RationalInterpolationRuntime SourceCountingReduction.GaussianInterpolationRuntime
abbrev Rows := List (List ℤ)
abbrev Input := Rows × Rows
abbrev rowsEncoding := encList (encList encIntBin)
abbrev encoding := encPair rowsEncoding rowsEncoding

def entry (x : Input) (k : ℤ) (i j : ℕ) := rowEntry x.1 i j+k*rowEntry x.2 i j
def table (x : Input) (k : ℤ) := tabulateTable x.1.length x.1.length (entry x k)
def observations (x : Input) : List Sample :=
  (List.range (x.1.length+1)).map (fun k : ℕ => ((k:ℤ),(detRows (table x k),1)))
def run (x : Input) := rationalAtI (observations x)

@[fun_prop] theorem table_time : ComputableInPolyTime (fun p : Input × ℤ => table p.1 p.2)
    (encPair encoding encIntBin) rowsEncoding := by
  unfold table entry
  fun_prop

@[fun_prop] theorem observations_time : ComputableInPolyTime observations encoding (encList sampleEncoding) := by
  unfold observations
  fun_prop

theorem polytime : ComputableInPolyTime run encoding gaussianEncoding :=
  rationalAtI_polytime.comp observations_time

noncomputable def pencil (x : Input) : Matrix (Fin x.1.length) (Fin x.1.length) ℚ[X] :=
  Matrix.of (fun i j => C ((rowEntry x.1 i j:ℤ):ℚ)+X*C ((rowEntry x.2 i j:ℤ):ℚ))
noncomputable def complexMatrix (x : Input) : Matrix (Fin x.1.length) (Fin x.1.length) ℂ :=
  Matrix.of (fun i j => (rowEntry x.1 i j:ℂ)+Complex.I*(rowEntry x.2 i j:ℂ))

private theorem degree (x : Input) : (pencil x).det.natDegree≤x.1.length := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro p _
  calc
    _ ≤ (((((p.sign:ℤ):ℚ[X]))).natDegree) + (∏ i,pencil x (p i) i).natDegree := natDegree_mul_le
    _ ≤ 0+∑ i,(pencil x (p i) i).natDegree := Nat.add_le_add (by simp) (natDegree_prod_le _ _)
    _ ≤ 0+∑ _i : Fin x.1.length,1 := by
      gcongr with i
      change (C _+X*C _ : ℚ[X]).natDegree≤1
      apply (natDegree_add_le ..).trans
      apply max_le (by simp)
      exact natDegree_mul_le.trans (by simp)
    _ = _ := by simp

private theorem sample_det (x : Input) (k : ℤ) :
    (pencil x).det.eval (k:ℚ)= (detRows (table x k):ℚ) := by
  let M : Matrix (Fin x.1.length) (Fin x.1.length) ℤ := Matrix.of (fun i j => entry x k i j)
  have ht : table x k=rowsOf M := by
    apply List.ext_getElem
    · simp [table,rowsOf]
    · intro i hi _
      apply List.ext_getElem
      · simp [table,tabulateTable,rowsOf]
      · intro j _ _
        simp [table,tabulateTable,rowsOf,M]
  rw [ht,detRows_eq]
  change (Polynomial.evalRingHom (k:ℚ)) _ = (Int.castRingHom ℚ) _
  rw [RingHom.map_det,RingHom.map_det]
  congr 1
  ext i j
  simp [pencil,M,entry,Polynomial.evalRingHom]

theorem correct (x : Input) : complexValue (run x)=(complexMatrix x).det := by
  have vals (s : Sample) (hs : s∈observations x) :
      (pencil x).det.eval (s.1:ℚ)=value s.2 := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
    simpa [value] using sample_det x k
  have h := rationalAtI_correct (observations x)
    (List.Nodup.map (fun i j h => by exact Int.ofNat_inj.mp (congrArg Prod.fst h)) List.nodup_range)
    (by
      rintro _ hs _ ht eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      have he : i=j := Int.ofNat_inj.mp eq
      subst j; rfl)
    (by intro s hs; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs; norm_num)
    (pencil x).det (by simp [observations]; exact degree x) vals
  rw [run,h,AlgHom.map_det]
  congr 1
  ext i j
  simp [pencil,complexMatrix]

end GaussianIntegerDeterminant
