import GluonHardness.AdjointColor

/-! Exact actual-table certificates used in color conservation. -/
namespace Color.ColorJacobi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Invariance of the actual antisymmetric three-color tensor. -/
theorem invariant_G : ∀ a b c d : ColorIndex,
    sum8 (fun k => ZRoot3.add (ZRoot3.mul (G a b k) (G k c d))
      (ZRoot3.add (ZRoot3.mul (G a c k) (G b k d))
        (ZRoot3.mul (G a d k) (G b c k)))) = ZRoot3.zero := by
  decide +kernel

/-- The actual adjoint commutator polynomial, before complex normalization. -/
theorem commutator_G : ∀ a b i j : ColorIndex,
    sum8 (fun k => ZRoot3.add (ZRoot3.mul (G a i k) (G b k j))
      (ZRoot3.neg (ZRoot3.mul (G b i k) (G a k j)))) =
      ZRoot3.neg (sum8 (fun k => ZRoot3.mul (G a b k) (G k i j))) := by
  decide +kernel

#print axioms invariant_G
#print axioms commutator_G
end Color.ColorJacobi
