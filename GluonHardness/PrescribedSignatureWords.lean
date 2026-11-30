import GluonHardness.CoupledPrescribedMaps
import GluonHardness.CollectiveSplitCompression

noncomputable section
namespace Color.PrescribedSignatureWords
open DipoleWordBounds DepolarizationMixing DipoleDuality RetainedWordTrace CoupledPrescribedMaps
open AdjointColor GadgetPowers RepeatedPairMoments SplitPairSignatures CollectiveSplitCompression SplittingChannel
open scoped Matrix Kronecker
set_option maxHeartbeats 1200000

def pair : PairIndex ≃ StateConfiguration 2 where
  toFun p := ![p.1,p.2]
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def reindex (A : StateMatrix 2) : Pair := A.submatrix pair pair

theorem reindex_mul (A B : StateMatrix 2) : reindex (A*B)=reindex A*reindex B := by
  ext i j
  exact (pair.sum_comp (fun k => A (pair i) k*B k (pair j))).symm

theorem reindex_trace (A : StateMatrix 2) : Matrix.trace (reindex A)=Matrix.trace A := pair.sum_comp (fun k => A k k)

theorem reindex_one : reindex 1=1 := by
  ext i j; simp [reindex,Matrix.one_apply]

@[simp] theorem pair0 (i : PairIndex) : pair i 0=i.1 := rfl
@[simp] theorem pair1 (i : PairIndex) : pair i 1=i.2 := rfl

theorem reindex_local (e : ColorIndex) :
    reindex (localAdjoint (0:Fin 2) e)=left e ∧ reindex (localAdjoint (1:Fin 2) e)=right e := by
  constructor <;> ext ⟨a,b⟩ ⟨c,d⟩ <;>
    simp [reindex,localAdjoint,CollectiveSplitCompression.left,CollectiveSplitCompression.right,
      Matrix.kronecker_apply,Matrix.one_apply,Fin.forall_fin_two,ite_mul,mul_ite]

def same (O : Pair) : Pair := ∑ e : ColorIndex, (right e*O*right e+right e*O*right e)

theorem reindex_maps (O : StateMatrix 2) :
    reindex (dipoleMap 0 1 O)=E (reindex O) ∧ reindex (dipoleMap 1 1 O)=same (reindex O) := by
  have hsum (f : ColorIndex → StateMatrix 2) : reindex (∑ e,f e)=∑ e,reindex (f e) := by ext i j; simp only [reindex,Matrix.submatrix_apply,Matrix.sum_apply]
  have hadd (x y : StateMatrix 2) : reindex (x+y)=reindex x+reindex y := rfl
  constructor <;> simp only [dipoleMap,hsum,hadd,reindex_mul,(reindex_local _).1,(reindex_local _).2,
    same,E,left,right]

def slice (e : ColorIndex) : Pair := fun i j => V (i,e) j

theorem charge_slice (e : ColorIndex) : right e=(Complex.I*sqrtThree) • slice e := by
  have hs : sqrtThree≠0 := by intro h; have hh := sqrtThree_mul; rw [h] at hh; norm_num at hh
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : a=c
  · subst c
    simp [right,slice,V,split,adjointMatrix_eq,Matrix.one_apply,real_G_cyclic e b d,real_G_swap_last b e d]
    field_simp
  · simp [right,slice,V,Matrix.one_apply,h]

private theorem decompose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (ι×κ) ι ℂ) (O : Matrix ι ι ℂ) :
    A.conjTranspose*(O ⊗ₖ (1 : Matrix κ κ ℂ))*A =
    ∑ e : κ,(show Matrix ι ι ℂ from fun i j => A (i,e) j).conjTranspose*O*(show Matrix ι ι ℂ from fun i j => A (i,e) j) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]; rfl

theorem compress_slices (O : Pair) : compress O=∑ e : ColorIndex,(slice e).conjTranspose*O*slice e :=
  decompose V O

theorem same_compress (O : Pair) : same O = (6 : ℂ) • compress O := by
  have h (e : ColorIndex) : right e*O*right e = (3:ℂ) • ((slice e).conjTranspose*O*slice e) := by
    have herm : (right e).conjTranspose=right e := by
      simp [right,Matrix.conjTranspose_kronecker,adjoint_hermitian_matrix]
    conv_lhs => lhs; lhs; rw [←herm,charge_slice]
    rw [charge_slice,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    congr 1
    simp [sqrtThree_star,mul_mul_mul_comm,sqrtThree_mul]
  rw [same,compress_slices,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro e _; rw [h,←add_smul]; norm_num

def probes (b : ℕ) : List (Fin 2 × Fin 2) := List.replicate b (0,1)
def splitWord (b : ℕ) : List (Fin 2 × Fin 2) := (1,1)::probes b
def prefixed (b : ℕ) : List (Fin 2 × Fin 2) := (0,1)::splitWord b

theorem probes_observable (b : ℕ) : reindex (wordObservable (probes b))=moment b := by
  induction b with
  | zero => exact reindex_one
  | succ b ih => rw [probes,List.replicate_succ,wordObservable,(reindex_maps _).1]; exact congrArg E ih

theorem split_observable (b : ℕ) : reindex (wordObservable (splitWord b)) = (6:ℂ) • K b := by
  rw [splitWord,wordObservable,(reindex_maps _).2,probes_observable,same_compress]; rfl

theorem prefixed_observable (b : ℕ) : reindex (wordObservable (prefixed b)) = (6:ℂ) • E (K b) := by
  rw [prefixed,wordObservable,(reindex_maps _).1,split_observable]
  simp only [E,mul_smul_comm,smul_mul_assoc,←smul_add,Finset.smul_sum]

def measured (g : ℝ) (w : List (Fin 2 × Fin 2)) (ρ : StateMatrix 2) :=
  (factor g)^w.length * Matrix.trace (retainedWord w ⟨0,ρ⟩).2

private theorem measured_eq (g : ℝ) (w : List (Fin 2 × Fin 2)) (ρ : StateMatrix 2) :
    measured g w ρ=(factor g)^w.length * Matrix.trace (reindex (wordObservable w)*reindex ρ) := by
  unfold measured
  rw [retainedWord_trace (r:=2) w (⟨0,ρ⟩ : GrowingState 2),←reindex_mul,reindex_trace]; rfl

theorem split_signature (g : ℝ) (b : ℕ) (ρ : StateMatrix 2) :
    measured g (splitWord b) ρ=(3*(g:ℂ)^2)*(factor g)^b * Matrix.trace (K b*reindex ρ) := by
  rw [measured_eq,split_observable,Matrix.smul_mul,Matrix.trace_smul]
  simp only [splitWord,probes,List.length_cons,List.length_replicate,pow_succ,factor,smul_eq_mul]; ring

theorem prefixed_signature (g : ℝ) (b : ℕ) (ρ : StateMatrix 2) :
    measured g (prefixed b) ρ=(3*(g:ℂ)^2)*(factor g)^(b+1) * Matrix.trace (E (K b)*reindex ρ) := by
  rw [measured_eq,prefixed_observable,Matrix.smul_mul,Matrix.trace_smul]
  simp only [prefixed,splitWord,probes,List.length_cons,List.length_replicate,pow_succ,factor,smul_eq_mul]; ring

end Color.PrescribedSignatureWords
