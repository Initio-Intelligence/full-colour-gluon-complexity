import GluonHardness.ColorProjectionBound

/-! Summing the complete DDM color tensor against the two endpoint vectors and
Cartan directions agrees with the scalar color-chain formula, at finite SU(3).
The finite sum includes every external color assignment. -/
noncomputable section
namespace Color.DDMColorContraction
open ColorProjectionBound ProjectedColorChain ProjectedParkeTaylor SpinorEikonal
open scoped Matrix
variable {n : ℕ}

def colors (a b : Fin n) (u : ColorIndex × ColorIndex) (i : Fin n) : ColorIndex :=
  if i=a then u.1 else if i=b then u.2 else 2

private theorem colors_injective {a b : Fin n} (hab : a≠b) : Function.Injective (colors a b) := by
  intro u v h
  exact Prod.ext (by simpa [colors] using congrFun h a)
    (by simpa [colors,Ne.symm hab] using congrFun h b)

private theorem tensor_on {a b : Fin n} (hab : a≠b) (u : ColorIndex × ColorIndex) :
    tensor (direction a b) (colors a b u)=positive u.1*negative u.2 := by
  unfold tensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (show b∈(Finset.univ.erase a) from Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)]
  have h : ∏ i ∈ (Finset.univ.erase a).erase b,direction a b i (colors a b u i)=1 := by
    apply Finset.prod_eq_one
    intro i hi
    obtain ⟨hb,hs⟩ := Finset.mem_erase.mp hi
    have ha := (Finset.mem_erase.mp hs).1
    simp [direction,colors,cartan,ha,hb]
  rw [h]
  simp [direction,colors,Ne.symm hab]

private theorem tensor_outside {a b : Fin n} (c : Fin n → ColorIndex)
    (hc : c ∉ (Finset.univ.image (colors a b))) : tensor (direction a b) c=0 := by
  have hn : ∃ i,i≠a ∧ i≠b ∧ c i≠2 := by
    by_contra! h
    apply hc
    refine Finset.mem_image.mpr ⟨(c a,c b),Finset.mem_univ _,?_⟩
    funext i
    by_cases ha : i=a <;> by_cases hb : i=b <;> simp_all [colors]
  obtain ⟨i,ha,hb,hi⟩ := hn
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [direction,cartan,ha,hb,hi]

theorem contract_endpoints {a b : Fin n} (hab : a≠b) (F : (Fin n → ColorIndex) → ℂ) :
    contract (direction a b) F = ∑ u : ColorIndex, ∑ v : ColorIndex,
      positive u * negative v * F (colors a b (u,v)) := by
  unfold contract
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (colors a b)) (s₂ := Finset.univ)
    (Finset.subset_univ _) (fun c _ hc => by rw [tensor_outside c hc,zero_mul])]
  rw [Finset.sum_image (colors_injective hab).injOn]
  simp only [tensor_on hab,Fintype.sum_prod_type]

def chainFor (c : Fin n → ColorIndex) (a b : Fin n) (l : List (Fin n)) : ℂ :=
  ((l.map fun j => generator (c j)).prod) (c a) (c b)

private theorem order_const (a b : Fin n) (u : ColorIndex × ColorIndex) (l : List (Fin n))
    (ha : a∉l) (hb : b∉l) :
    (l.map (fun j => generator (colors a b u j))).prod=(generator 2)^l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have ha' : a≠j ∧ a∉l := by simpa using ha
    have hb' : b≠j ∧ b∉l := by simpa using hb
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih ha'.2 hb'.2,pow_succ']
    simp [colors,Ne.symm ha'.1,Ne.symm hb'.1]

theorem single_chain {a b : Fin n} (hab : a≠b) (l : List (Fin n)) (ha : a∉l) (hb : b∉l) :
    contract (direction a b) (fun c => chainFor c a b l)=(-rootTwo)^l.length := by
  rw [contract_endpoints hab]
  rw [←chain]
  simp only [chainFor,order_const a b _ l ha hb]
  simp [colors,Ne.symm hab,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

def ddm (g : ℂ) (s : Fin n → RealNullSpinors.Spinor) (a b : Fin n) (l : List (Fin n))
    (c : Fin n → ColorIndex) : ℂ :=
  (l.permutations'.map (fun order => g^l.length * chainFor c a b order * orderedTerm s a b order)).sum

theorem ddm_projection {a b : Fin n} (hab : a≠b) (g : ℂ) (s : Fin n → RealNullSpinors.Spinor)
    (l : List (Fin n)) (ha : a∉l) (hb : b∉l) :
    contract (direction a b) (ddm g s a b l)=projected g s a b l := by
  have swap (L : List (List (Fin n))) :
      contract (direction a b) (fun c => (L.map (fun order =>
        g^l.length * chainFor c a b order * orderedTerm s a b order)).sum) =
      (L.map (fun order => g^l.length *
        contract (direction a b) (fun c => chainFor c a b order) * orderedTerm s a b order)).sum := by
    induction L with
    | nil => simp [contract]
    | cons t L ih =>
      simp only [List.map_cons,List.sum_cons]
      unfold contract at *
      simp only [mul_add,Finset.sum_add_distrib,ih]
      congr 1
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      ring
  unfold ddm projected
  rw [swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have h := List.mem_permutations'.mp ht
  rw [single_chain hab t (fun hn => ha (h.mem_iff.mp hn)) (fun hn => hb (h.mem_iff.mp hn)),chain]

theorem projected_le_colors {a b : Fin n} (hab : a≠b) (g : ℂ) (s : Fin n → RealNullSpinors.Spinor)
    (l : List (Fin n)) (ha : a∉l) (hb : b∉l) :
    Complex.normSq (projected g s a b l) ≤ ∑ c, Complex.normSq (ddm g s a b l c) := by
  rw [←ddm_projection hab g s l ha hb]
  exact contraction_le _ (direction_unit a b) _

end Color.DDMColorContraction
