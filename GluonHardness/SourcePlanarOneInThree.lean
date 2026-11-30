module

public import Complexity.Computability.Complexity.CookLevin.Counting
public import Complexity.Computability.Complexity.Problems.SharpThreeSAT
public import Complexity.Computability.Complexity.Problems.PlanarPositiveOneInThreeSAT
import Lean.Util.CollectAxioms

/-! A concrete first source reduction: unrestricted #SAT to a positive exact-one
formula with an explicitly supplied planar incidence drawing. No planar chromatic
or Tutte hardness statement is assumed or asserted here. -/

@[expose] public section

namespace SourceCountingReduction
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- The actual executable composition, retaining the emitted planar drawing. -/
def compile (φ : CNF ℕ) : CNF ℕ × Graph.OrthogonalDrawing :=
  toDrawnPlanarPositiveOneInExactThreeSATThree (toSharpThreeSAT φ)

/-- The unguarded exact-one count equals the original ordinary CNF count.
Both count assignments only to variables occurring in their respective formulas. -/
theorem count_compile (φ : CNF ℕ) : (compile φ).1.oneModelCount = SharpSAT φ := by
  change (toPlanarPositiveOneInExactThreeSATThree (toSharpThreeSAT φ)).oneModelCount =
    φ.modelCount
  exact (oneModelCount_toPlanarPositiveOneInExactThreeSATThree (toSharpThreeSAT φ)
    (fun _ hc => length_le_three_of_mem_toSharpThreeSAT hc)).trans
      (modelCount_toSharpThreeSAT φ)

/-- Three distinct variables in each output clause, positive literals only,
and at most three literal occurrences of any output variable. -/
theorem syntax_compile (φ : CNF ℕ) :
    (∀ c ∈ (compile φ).1, c.length = 3 ∧ (c.map Prod.fst).Nodup) ∧
    OneSAT.positiveCheck (compile φ).1 = true ∧
    (∀ v, (compile φ).1.vars.count v ≤ 3) :=
  ⟨exactClauses_toPlanarPositiveOneInExactThreeSATThree _,
    positive_toPlanarPositiveOneInExactThreeSATThree _,
    count_vars_toPlanarPositiveOneInExactThreeSATThree_le _⟩

/-- Geometric planarity of the actual output incidence graph, including the
full real-segment intersection conditions of the supplied orthogonal drawing. -/
theorem drawing_compile (φ : CNF ℕ) :
    Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph (compile φ).1) (compile φ).2 :=
  isPlanarOrthogonalDrawing_toDrawnPlanarPositiveOneInExactThreeSATThree _

/-- Concrete multitape-machine polynomial time under the native binary encodings. -/
@[fun_prop]
theorem computableInPolyTime_compile :
    ComputableInPolyTime compile encCNF (encPair encCNF Graph.encOrthogonalDrawing) :=
  computableInPolyTime_toDrawnPlanarPositiveOneInExactThreeSATThree.comp
    computableInPolyTime_toSharpThreeSAT

/-- Neither the syntax guard nor the supplied-drawing guard discards output models. -/
theorem guarded_count_compile (φ : CNF ℕ) :
    SharpDrawnPlanarPositiveOneInExactThreeSATThree (compile φ) = SharpSAT φ := by
  rw [SharpDrawnPlanarPositiveOneInExactThreeSATThree, ite_eq_left (drawing_compile φ)]
  exact (sharpPositiveOneInExactThreeSATThree_toPlanarPositiveOneInExactThreeSATThree
    (toSharpThreeSAT φ)).trans (sharpThreeSAT_toSharpThreeSAT φ)

/-- A proved parsimonious reduction, with its instance map and runtime supplied. -/
theorem sharpSAT_to_drawnPlanarPositiveOneInThree :
    ParsimoniousReducible encCNF (encPair encCNF Graph.encOrthogonalDrawing) SharpSAT
      SharpDrawnPlanarPositiveOneInExactThreeSATThree :=
  ⟨compile, computableInPolyTime_compile, fun φ => (guarded_count_compile φ).symm⟩

/-- Actual #P-hardness of the drawn planar positive exact-one source. This is
obtained from the pinned Cook–Levin theorem, with no user-supplied hardness premise. -/
theorem drawnPlanarPositiveOneInThree_sharpPHard :
    SharpPHard (encPair encCNF Graph.encOrthogonalDrawing)
      SharpDrawnPlanarPositiveOneInExactThreeSATThree :=
  CookLevin.SharpSAT_sharpPHard.trans sharpSAT_to_drawnPlanarPositiveOneInThree

#print axioms count_compile
#print axioms syntax_compile
#print axioms drawing_compile
#print axioms computableInPolyTime_compile
#print axioms sharpSAT_to_drawnPlanarPositiveOneInThree
#print axioms drawnPlanarPositiveOneInThree_sharpPHard

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``count_compile, ``syntax_compile, ``drawing_compile,
      ``computableInPolyTime_compile, ``sharpSAT_to_drawnPlanarPositiveOneInThree,
      ``drawnPlanarPositiveOneInThree_sharpPHard] do
    let axs ← collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name}: {unexpected}"
  logInfo "Concrete planar positive exact-one source reduction axiom check passed."

end SourceCountingReduction
