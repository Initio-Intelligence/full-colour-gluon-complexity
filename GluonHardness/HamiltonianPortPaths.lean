import GluonHardness.HamiltonianPortGadgets

namespace HamiltonianPortGadgets
open Finset SimpleGraph Equiv HamiltonianGadgetRows

def routeEdges (rows : List Row) (walk : List ℕ) : Finset ℕ :=
  (walk.zip walk.tail).foldr (fun ij acc =>
    (labels rows[ij.1]! ∩ labels rows[ij.2]!) ∪ acc) ∅

def spans (rows : List Row) (walk : List ℕ) : Bool :=
  decide (walk.Perm (List.range rows.length) ∧ ∀ ij ∈ walk.zip walk.tail,
    (labels rows[ij.1]! ∩ labels rows[ij.2]!).Nonempty)

def forcedPath : List ℕ := [0,3,6,5,2,1,4,7,8]
def upperPath : List ℕ := [0,4,5,1,2,6,7,3]
def lowerPath : List ℕ := [4,0,1,5,6,2,3,7]
def clausePath : Fin 3 → List ℕ := ![
  [0,4,5,7,6,2,3,1],
  [0,2,6,4,5,7,3,1],
  [0,2,3,7,6,4,5,1]]

theorem required_path : spans required.rows forcedPath=true ∧
    forcedPath.head?=some 0 ∧ forcedPath.getLast?=some 8 := by decide

theorem xor_paths :
    spans exclusive.rows upperPath=true ∧ spans exclusive.rows lowerPath=true ∧
    exclusive.forced⊆routeEdges exclusive.rows upperPath ∧ exclusive.forced⊆routeEdges exclusive.rows lowerPath ∧
    upperPath.head?=some 0 ∧ upperPath.getLast?=some 3 ∧
    lowerPath.head?=some 4 ∧ lowerPath.getLast?=some 7 := by decide

theorem clause_paths (i : Fin 3) : spans clause.rows (clausePath i)=true ∧
    clause.forced⊆routeEdges clause.rows (clausePath i) ∧
    ({0,4,2} : Finset ℕ) \ routeEdges clause.rows (clausePath i) = {![0,4,2] i} ∧
    (clausePath i).head?=some 0 ∧ (clausePath i).getLast?=some 1 := by decide +revert

theorem shared_adj {V : Type*} {G : SimpleGraph V} {rs : List Row} (o : Occurrence rs G)
    {i j : Fin rs.length} (hne : i≠j) (hs : (labels rs[i] ∩ labels rs[j]).Nonempty) :
    G.Adj (o.vertex i) (o.vertex j) := by
  obtain ⟨e,he⟩ := hs
  obtain ⟨k,hk⟩ := label_index (mem_inter.mp he).1
  obtain ⟨l,hl⟩ := label_index (mem_inter.mp he).2
  have eq := (o.ends i k).symm.trans ((congrArg o.edge (hk.symm.trans hl)).trans (o.ends j l))
  rcases Sym2.eq_iff.mp eq with ⟨h,_⟩|⟨_,h⟩
  · exact (hne (o.vertex.injective h)).elim
  · exact h ▸ (o.neighbor i k).property

end HamiltonianPortGadgets
