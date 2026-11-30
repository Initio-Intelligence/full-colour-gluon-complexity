import GluonHardness.ColorData

namespace Color.FundamentalGenerators

/-- Exact complex numbers with real and imaginary parts in Z[sqrt(3)]. -/
abbrev Entry := ZRoot3 × ZRoot3

def add (x y : Entry) : Entry := (ZRoot3.add x.1 y.1, ZRoot3.add x.2 y.2)
def neg (x : Entry) : Entry := (ZRoot3.neg x.1, ZRoot3.neg x.2)
def mul (x y : Entry) : Entry :=
  (ZRoot3.add (ZRoot3.mul x.1 y.1) (ZRoot3.neg (ZRoot3.mul x.2 y.2)),
   ZRoot3.add (ZRoot3.mul x.1 y.2) (ZRoot3.mul x.2 y.1))
def realEntry (x : ZRoot3) : Entry := (x, ZRoot3.zero)
def imagEntry (x : ZRoot3) : Entry := (ZRoot3.zero, x)
def zero : Entry := realEntry ZRoot3.zero

/-- Six times the Hermitian generators T_a = lambda_a/2, in the conventional
Gell-Mann order. Scaling clears the denominators, including 1/sqrt(3). -/
def generator (a : Fin 8) (i j : Fin 3) : Entry :=
  match a.val, i.val, j.val with
  | 0, 0, 1 | 0, 1, 0 => realEntry (3, 0)
  | 1, 0, 1 => imagEntry (-3, 0)
  | 1, 1, 0 => imagEntry (3, 0)
  | 2, 0, 0 => realEntry (3, 0)
  | 2, 1, 1 => realEntry (-3, 0)
  | 3, 0, 2 | 3, 2, 0 => realEntry (3, 0)
  | 4, 0, 2 => imagEntry (-3, 0)
  | 4, 2, 0 => imagEntry (3, 0)
  | 5, 1, 2 | 5, 2, 1 => realEntry (3, 0)
  | 6, 1, 2 => imagEntry (-3, 0)
  | 6, 2, 1 => imagEntry (3, 0)
  | 7, 0, 0 | 7, 1, 1 => realEntry (0, 1)
  | 7, 2, 2 => realEntry (0, -2)
  | _, _, _ => zero

def sum3 (f : Fin 3 → Entry) : Entry := add (f 0) (add (f 1) (f 2))
def sum8 (f : Fin 8 → Entry) : Entry :=
  add (f 0) (add (f 1) (add (f 2) (add (f 3)
    (add (f 4) (add (f 5) (add (f 6) (f 7)))))))
def matrixMul (A B : Fin 3 → Fin 3 → Entry) (i j : Fin 3) : Entry :=
  sum3 (fun k => mul (A i k) (B k j))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact fundamental commutator table: [6T_a,6T_b] = 3 i sum_c G_abc (6T_c).
This finite certificate uses the actual G table, not an assumed Lie relation. -/
theorem scaled_commutator : ∀ (a b : Fin 8) (i j : Fin 3),
    add (matrixMul (generator a) (generator b) i j)
      (neg (matrixMul (generator b) (generator a) i j)) =
    sum8 (fun c => mul (imagEntry (ZRoot3.scale 3 (G a b c))) (generator c i j)) := by
  decide +kernel

#print axioms scaled_commutator

def conjugate (x : Entry) : Entry := (x.1, ZRoot3.neg x.2)

theorem scaled_hermitian : ∀ (a : Fin 8) (i j : Fin 3),
    conjugate (generator a j i) = generator a i j := by
  decide +kernel

theorem scaled_traceless : ∀ a : Fin 8,
    sum3 (fun i => generator a i i) = zero := by
  decide +kernel

theorem scaled_trace_pair : ∀ a b : Fin 8,
    sum3 (fun i => matrixMul (generator a) (generator b) i i) =
      realEntry (if a = b then (18, 0) else (0, 0)) := by
  decide +kernel

#print axioms scaled_hermitian
#print axioms scaled_traceless
#print axioms scaled_trace_pair
end Color.FundamentalGenerators
