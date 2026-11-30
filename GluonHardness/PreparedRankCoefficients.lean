import GluonHardness.PhysicalRankArray

/-! An explicit four-term linear form for every momentum-dependent coefficient.
All basis coefficients and quartic coefficients are fixed real color constants. -/
noncomputable section
namespace Color.PreparedRankCoefficients
open FourGluonSeed TreeAmplitudeModel TreePartitions SeparableTreeVertices VertexArrayProgram
open ColoredTransformTable ColoredArrayConvolution ColoredRankedConvolution PhysicalRankArray RankArrayProgram

def linearWeight (o i j : Component) : R4 →ₗ[ℝ] ℝ where
  toFun := leftWeight o i j
  map_add' p q := by
    simp only [leftWeight,coord,joinTwo,Finset.sum_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    simp only [cubicVertex,cubicCurrent,dot,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Pi.sub_apply,Pi.neg_apply,Pi.add_apply]
    ring
  map_smul' t p := by
    simp only [leftWeight,coord,joinTwo,Finset.sum_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    simp only [cubicVertex,cubicCurrent,dot,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Pi.sub_apply,Pi.neg_apply,Pi.add_apply]
    ring

def unit (u : Fin 4) : R4 := fun k => if k=u then 1 else 0

theorem basis_sum (p : R4) : (∑ u : Fin 4,p u • unit u)=p := by
  funext k; simp [unit,Finset.sum_apply]

def form (o i j : Component) (p : R4) := ∑ u : Fin 4,p u*leftWeight o i j (unit u)

theorem left_form (o i j : Component) (p : R4) : form o i j p=leftWeight o i j p := by
  have h := congrArg (linearWeight o i j) (basis_sum p)
  simpa [form,map_sum,map_smul,linearWeight] using h

theorem right_form (o i j : Component) (p : R4) : form o j i p=rightWeight o i j p := by
  rw [left_form,rightWeight,leftWeight,joinTwo_swap]

def subsetSum {n : ℕ} (p : Fin n → R4) (s : Finset (Fin n)) (u : Fin 4) : ℝ :=
  ((List.finRange n).map (fun i => if i∈s then p i u else 0)).sum

theorem subset_eq {n : ℕ} (p : Fin n → R4) (s : Finset (Fin n)) : subsetSum p s=subsetMomentum p s := by
  funext u
  simp [subsetSum,subsetMomentum,←List.ofFn_eq_map,Finset.sum_apply,List.sum_ofFn,←Finset.sum_filter]

def prepared {q n : ℕ} (d : Legs q n) : Data ℝ q n where
  weights :=
    {left := fun o i j => tabulate q n (fun x => form o i j (subsetSum d.p (support x))),
     right := fun o i j => tabulate q n (fun x => form o j i (subsetSum d.p (support x))),
     four := fun o i j k => tabulate q n (fun _ => contact o i j k)}
  half := (2:ℝ)⁻¹
  sixth := (6:ℝ)⁻¹
  propagator := tabulate q n (fun x => let a := subsetSum d.p (support x); (dot a a)⁻¹)
  singleton := make (fun o => tabulate q n (fun x => singletonValue d x o))

theorem agrees {q n : ℕ} (d : Legs q n) : prepared d=data d := by
  simp only [prepared,data,VertexArraySemantics.weights,subset_eq,left_form]
  congr 2
  funext o i j
  congr 1; funext x
  rw [rightWeight,leftWeight,joinTwo_swap]

end Color.PreparedRankCoefficients
