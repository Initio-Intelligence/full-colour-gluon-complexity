import GluonHardness.BinaryGaussianArithmetic
import GluonHardness.GaussianIntegerDeterminant

/-! A square Gaussian-rational matrix encoded by lists of binary integer triples.
A common denominator reduces its determinant to a Gaussian-integer determinant. -/
namespace GaussianRationalDeterminant
open Turing.MultiTapeTM Matrix Cslib Cslib.Circuits.Rational
open BinaryGaussianArithmetic SourceCountingReduction.GaussianInterpolationRuntime
abbrev Rows := List (List G)
abbrev encoding := encList (encList enc)
def common (x : Rows) := (x.flatten.map Prod.snd).prod
def parts (x : Rows) : GaussianIntegerDeterminant.Input :=
  let D := common x
  (x.map (fun row => row.map (fun z => z.1.1*(D/z.2))),
   x.map (fun row => row.map (fun z => z.1.2*(D/z.2))))
def run (x : Rows) : G :=
  times (join (GaussianIntegerDeterminant.run (parts x)))
    (inverse (integer ((List.replicate x.length (common x)).prod)))

@[fun_prop] theorem common_time : ComputableInPolyTime common encoding encIntBin := by unfold common; fun_prop
@[fun_prop] theorem parts_time : ComputableInPolyTime parts encoding GaussianIntegerDeterminant.encoding := by
  unfold parts; fun_prop
attribute [local fun_prop] GaussianIntegerDeterminant.polytime
@[fun_prop] theorem polytime : ComputableInPolyTime run encoding enc := by unfold run; fun_prop

private theorem pencil_valid (x : GaussianIntegerDeterminant.Input) :
    SourceCountingReduction.GaussianRecoveryRuntime.Valid (GaussianIntegerDeterminant.run x) := by
  have h : ∀ s ∈ GaussianIntegerDeterminant.observations x,s.2.2≠0 := by
    intro s hs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
    norm_num
  exact ⟨realAtI_den_ne_zero _ h,imagAtI_den_ne_zero _ h⟩

theorem valid (x : Rows) : Valid (run x) :=
  valid_times (valid_join _ (pencil_valid _)) (valid_inverse _)

def rows {n : ℕ} (A : Matrix (Fin n) (Fin n) G) : Rows :=
  List.ofFn (fun i => List.ofFn (A i))

private theorem common_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) G) (h : ∀ i j, Valid (A i j)) :
    common (rows A) ≠ 0 ∧ ∀ i j, (A i j).2 ∣ common (rows A) := by
  constructor
  · apply List.prod_ne_zero
    intro hz
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hz
    obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
    exact h i j he
  · intro i j
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨A i j,List.mem_flatten.mpr
      ⟨List.ofFn (A i),List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩,rfl⟩

theorem correct {n : ℕ} (A : Matrix (Fin n) (Fin n) G) (h : ∀ i j, Valid (A i j)) :
    val (run (rows A)) = (A.map val).det := by
  let D := common (rows A)
  obtain ⟨hn,hd⟩ := common_spec A h
  have hD : (D:ℂ) ≠ 0 := by exact_mod_cast hn
  let x := parts (rows A)
  have hx : x.1.length=n := by simp [x,parts,rows]
  let e := finCongr hx
  have hm : GaussianIntegerDeterminant.complexMatrix x =
      ((D:ℂ) • (A.map val)).submatrix e e := by
    ext i j
    let u := A (e i) (e j)
    have hz : (u.2:ℂ)≠0 := by exact_mod_cast h (e i) (e j)
    have hd' : ((D/u.2:ℤ):ℂ)*u.2 = D := by exact_mod_cast Int.ediv_mul_cancel (hd (e i) (e j))
    have hi : i.val<n := hx ▸ i.isLt
    have hj : j.val<n := hx ▸ j.isLt
    change (rowEntry x.1 i j:ℂ)+Complex.I*(rowEntry x.2 i j:ℂ)=D*val u
    have hr : rowEntry x.1 i j=u.1.1*(D/u.2) := by
      simp [x,parts,rows,rowEntry,List.getD_eq_getElem?_getD,hi,hj,u,e,D]
      rfl
    have hs : rowEntry x.2 i j=u.1.2*(D/u.2) := by
      simp [x,parts,rows,rowEntry,List.getD_eq_getElem?_getD,hi,hj,u,e,D]
      rfl
    rw [hr,hs]
    simp only [Int.cast_mul,val,EncodedSeedCoordinates.realize]
    field_simp
    linear_combination (u.1.1+Complex.I*u.1.2)*hd'
  rw [run,val_times,val_join _ (pencil_valid _),GaussianIntegerDeterminant.correct,val_inverse,val_integer]
  change (GaussianIntegerDeterminant.complexMatrix x).det * _ = _
  rw [hm,Matrix.det_submatrix_equiv_self,Matrix.det_smul]
  have hl : (rows A).length=n := by simp [rows]
  simp only [Fintype.card_fin,hl,List.prod_replicate,Int.cast_pow]
  change (D:ℂ)^n * _ * ((D:ℂ)^n)⁻¹ = _
  field_simp

end GaussianRationalDeterminant
