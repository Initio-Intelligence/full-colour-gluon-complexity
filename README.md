# Full-colour gluon scattering is as hard as counting

This repository has a Lean 4 formalization of the hardness theorem in the
paper *Full-Colour Gluon Scattering Is as Hard as Counting*
([`paper/full_colour_gluon_hardness.pdf`](paper/full_colour_gluon_hardness.pdf)).

Fix a nonzero real coupling `g` that is computable in polynomial time. This
includes every nonzero real algebraic number. Consider the problem of
computing the full-colour, helicity-summed tree-level SU(3) gluon observable
to relative error `2^(-k)` for real massless momenta of polynomial bit length.
The theorem says that a polynomial-time algorithm for this problem would give
`#P ⊆ FP`. A bounded-error randomized algorithm would give `#P ⊆ FBPP`.

## Main theorems

The theorems are in `GluonHardness/ComputableCouplingCountingPhysicalHardness.lean`,
in namespace `SourceCountingReduction.ComputableCouplingCountingPhysicalHardness`.

| Lean name | Statement |
|---|---|
| `SharpP_subset_FP`, `FP_eq_SharpP` | a deterministic polynomial-time evaluator gives `#P ⊆ FP` |
| `SharpP_subset_FBPP` | a bounded-error randomized evaluator gives `#P ⊆ FBPP` |
| `P_eq_NP`, `NP_subset_BPP` | the decision consequences |
| `no_deterministic_evaluator`, `no_randomized_evaluator` | the contrapositive forms |

The statement depends on these definitions:

- the tree amplitude and the observable, built from the Feynman-gauge vertices
  and propagators with the SU(3) structure constants entered exactly
  (`TreeCouplingAmplitude.lean`, `TreeInclusiveObservable`);
- the accuracy requirement (`FixedCouplingPhysicalEvaluator.Accurate`) and the
  input promise (`PhysicalEvaluatorPromise.Within`, `SharedPhysicalQuery.lean`);
- polynomial-time computable reals
  (`ComputableCouplingNormalization.PolyTimeComputableReal`);
- the classes `FP` and `FBPP` (`ExactCountingClasses.lean`).

Turing machines, polynomial time, `P`, `NP`, `BPP` and `#P` come from
[complexitylib](https://github.com/cslib-community/complexitylib) at a pinned
revision.

The development also formalizes several other results from the paper:

- the `#P`-hardness of the SU(3) cubic-graph colour sums;
- the positive lower bound on the observable, with the colour decomposition
  and the Parke–Taylor formula derived from the Feynman rules;
- the exact `17^n poly(n, L, k)` algorithm at fixed nonzero rational coupling;
- the `O(n^5)` evaluation of a single matrix-unit colour component of the MHV
  amplitude;
- the reductions behind the hardness of the inverse-square Hamiltonian-cycle
  sum.

## Building

Install [elan](https://github.com/leanprover/elan). Then run:

```sh
lake exe cache get   # downloads prebuilt Mathlib
lake build
```

`lean-toolchain` pins Lean `v4.36.0-rc2`. `lake-manifest.json` pins
complexitylib, cslib and Mathlib. A full build elaborates about 1050 modules.

Lean checks the axioms used by the main theorems while building
`ComputableCouplingCountingPhysicalHardnessAxioms.lean`, and the build fails if
any theorem depends on anything other than `propext`, `Classical.choice` and
`Quot.sound`. Many other modules print their axioms with `#print axioms`. No
module uses `sorry`.

## Licence

Copyright 2026 Initio Intelligence. Released under the Apache License 2.0; see
`LICENSE` and `NOTICE`.

`GluonHardness/PermutationCycles.lean` is adapted from Adam McKenna's
`EdgeInsertion.lean` (mysticflounder/lean-formalizations, commit `db02244`),
also under the Apache License 2.0; its original licence file is kept as
`LICENSE-PermutationCycles`.
