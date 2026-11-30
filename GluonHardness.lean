import GluonHardness.ComputableCouplingCountingPhysicalHardness

/-!
# Full-colour gluon scattering is as hard as counting

The main theorems are in
`SourceCountingReduction.ComputableCouplingCountingPhysicalHardness`.
For every nonzero polynomial-time computable real coupling `g`, an algorithm
computing the full-colour, helicity-summed SU(3) tree-level gluon observable
to relative error `2^(-k)` gives

* deterministically, `#P ⊆ FP` (`SharpP_subset_FP`, `FP_eq_SharpP`);
* with bounded error, `#P ⊆ FBPP` (`SharpP_subset_FBPP`).

`lake build` also checks every other module in `GluonHardness/`, including the
axiom inventories, which fail unless the listed theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.
-/
