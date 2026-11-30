import GluonHardness.GeometricBinaryReduction
import GluonHardness.EncodedCurrentDenominatorSemantics

namespace GeometricHamiltonian.BinaryReduction
open Finset Polynomial Labels SourceCountingReduction RationalInterpolationRuntime ActualWeightedThreshold
open Color.EncodedCurrentDenominatorSemantics
variable {m : ℕ} (G : Labels m)

def label (i : Fin m) : Edge := ((G.left i).val,(G.right i).val)
def encode := List.ofFn (label G)
@[simp] theorem length_encode : (encode G).length=m := by simp [encode]

theorem get_edge (i : Fin m) : (encode G).getD i.val (0,0)=label G i := by
  simp [encode,List.getD_eq_getElem?_getD,i.isLt]

theorem scaled_coordinates (i : Fin m) :
    (((coordinates m (label G i)).1:ℚ)=G.xcoord (step m) i*grid m) ∧
    (((coordinates m (label G i)).2:ℚ)=G.ycoord (step m) i*grid m) := by
  constructor <;> simp [coordinates,label,D,xcoord,ycoord,grid,step,pow_succ] <;> field_simp <;> ring

def decode (p : Point) := (value p.1,value p.2)

theorem query_correct (i : ℕ) :
    ((query (encode G) i).1.map decode)=List.ofFn (G.point (step m) (i+1)) ∧
    (query (encode G) i).2=bits m := by
  simp only [query,length_encode,List.map_map]
  refine ⟨?_,True.intro⟩
  unfold encode; rw [List.map_ofFn]; apply congrArg List.ofFn
  funext j
  obtain ⟨hx,hy⟩ := scaled_coordinates G j
  have hd : (2*(D m:ℚ))=grid m := by simp [D,grid,pow_succ,mul_comm]
  have hn : grid m≠0 := by unfold grid; positivity
  apply Prod.ext <;> simp [decode,value,point,Function.comp_def,hx,hy,hd,hn,←mul_assoc]

theorem pair_correct (i j : Fin m) (u : ℤ) :
    value (difference (encode G) u i j)=
      if i<j then (G.q (step m) (i,j)).eval (u:ℚ) else 1 := by
  rw [difference,length_encode,get_edge,get_edge]
  by_cases hij : i<j
  · simp only [show i.val<j.val from hij,if_pos,hij]
    obtain ⟨hx,hy⟩ := scaled_coordinates G i
    obtain ⟨hx',hy'⟩ := scaled_coordinates G j
    have hd : (2*(D m:ℚ))=grid m := by simp [D,grid,pow_succ,mul_comm]
    have hn : grid m≠0 := by unfold grid; positivity
    simp [value,hx,hy,hx',hy',hd,q]
    field_simp <;> ring
  · simp [hij,show ¬ i.val<j.val from hij,value]

theorem difference_valid (g : Graph) (u : ℤ) (i j : ℕ) : (difference g u i j).2≠0 := by
  unfold difference; split <;> simp [D]

theorem denom_valid (g : Graph) (u : ℤ) : (denom g u).2≠0 := by
  apply productFractions_valid
  intro p hp; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  apply productFractions_valid
  intro p hp; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  exact difference_valid g u i j

theorem denom_correct (u : ℤ) :
    value (denom (encode G) u)=(G.denominator (step m)).eval (u:ℚ) := by
  simp only [denom,length_encode,productFractions_value,List.map_map,Function.comp_def,
    range_map_ofFn,List.prod_ofFn]
  simp only [productFractions_value,List.map_map,List.map_ofFn,Function.comp_def,range_map_ofFn,List.prod_ofFn,
    pair_correct]
  rw [denominator,eval_prod,pairs,prod_filter,Fintype.prod_prod_type]

end GeometricHamiltonian.BinaryReduction
