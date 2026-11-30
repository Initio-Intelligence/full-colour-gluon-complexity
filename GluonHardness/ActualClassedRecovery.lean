import GluonHardness.GaussianRecoveryFunctional
import GluonHardness.EncodedHistogramEnumeration

/-! Explicit seven-loop coefficient decoding. The only interpolation samples are
supplied rational counts; the exponentially large coloring polynomial is not computed. -/
namespace SourceCountingReduction.ActualClassedRecovery
open RationalInterpolationRuntime IntegerCoefficientRuntime GaussianRecoveryRuntime
open scoped BigOperators
abbrev Seven (α : Type) := α × α × α × α × α × α × α
abbrev Input := (Nat × Seven Fraction) × List Fraction

def digit (d : Seven Nat) : Fin 7 → Nat := ![d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2]
def coords (z : Seven Fraction) : Fin 7 → Fraction := ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2]

def box (B : Nat) : List (Seven Nat) :=
  (List.range B) ×ˢ ((List.range B) ×ˢ ((List.range B) ×ˢ ((List.range B) ×ˢ
    ((List.range B) ×ˢ ((List.range B) ×ˢ (List.range B))))))

def exponent (B : Nat) (d : Seven Nat) : Nat :=
  d.1+B*d.2.1+B^2*d.2.2.1+B^3*d.2.2.2.1+B^4*d.2.2.2.2.1+
    B^5*d.2.2.2.2.2.1+B^6*d.2.2.2.2.2.2

def powerFraction (q : Fraction) (n : Nat) : Fraction :=
  (EncodedHistogramEnumeration.power q.1 n,EncodedHistogramEnumeration.power q.2 n)

def monomial (z : Seven Fraction) (d : Seven Nat) : Fraction :=
  mulFraction (powerFraction z.1 d.1)
    (mulFraction (powerFraction z.2.1 d.2.1)
      (mulFraction (powerFraction z.2.2.1 d.2.2.1)
        (mulFraction (powerFraction z.2.2.2.1 d.2.2.2.1)
          (mulFraction (powerFraction z.2.2.2.2.1 d.2.2.2.2.1)
            (mulFraction (powerFraction z.2.2.2.2.2.1 d.2.2.2.2.2.1)
              (powerFraction z.2.2.2.2.2.2 d.2.2.2.2.2.2))))))

def sampleCount (e : Nat) : Nat := e*(e+1)^6+1
def node (i : Nat) : Int := EncodedHistogramEnumeration.power 63 (2*(i+1))
def scaled (e : Nat) (q : Fraction) : Fraction := (EncodedHistogramEnumeration.power 64 e*q.1,q.2)
def samples (e : Nat) (ys : List Fraction) : List Sample :=
  ((List.range (sampleCount e)).zip ys).map (fun a => (node a.1,scaled e a.2))

def term (x : Input) (d : Seven Nat) : Fraction :=
  mulFraction (coefficient (exponent (x.1.1+1) d) (samples x.1.1 x.2)) (monomial x.1.2 d)
def terms (x : Input) : List Fraction := (box (x.1.1+1)).map (term x)
def recover (x : Input) : Fraction := sumFractions (terms x)

theorem powerFraction_valid (q : Fraction) (n : Nat) (hq : q.2≠0) : (powerFraction q n).2≠0 := by
  simpa [powerFraction,EncodedHistogramEnumeration.power] using pow_ne_zero n hq

theorem powerFraction_value (q : Fraction) (n : Nat) : value (powerFraction q n)=value q^n := by
  simp [powerFraction,EncodedHistogramEnumeration.power,value,div_pow]

theorem monomial_valid (z : Seven Fraction) (d : Seven Nat) (hz : ∀ i,(coords z i).2≠0) :
    (monomial z d).2≠0 := by
  have h0 := powerFraction_valid z.1 d.1 (hz 0)
  have h1 := powerFraction_valid z.2.1 d.2.1 (hz 1)
  have h2 := powerFraction_valid z.2.2.1 d.2.2.1 (hz 2)
  have h3 := powerFraction_valid z.2.2.2.1 d.2.2.2.1 (hz 3)
  have h4 := powerFraction_valid z.2.2.2.2.1 d.2.2.2.2.1 (hz 4)
  have h5 := powerFraction_valid z.2.2.2.2.2.1 d.2.2.2.2.2.1 (hz 5)
  have h6 := powerFraction_valid z.2.2.2.2.2.2 d.2.2.2.2.2.2 (hz 6)
  exact mul_ne_zero h0 (mul_ne_zero h1 (mul_ne_zero h2 (mul_ne_zero h3 (mul_ne_zero h4 (mul_ne_zero h5 h6)))))

theorem monomial_value (z : Seven Fraction) (d : Seven Nat) :
    value (monomial z d)=∏ i : Fin 7,value (coords z i)^(digit d i) := by
  simp [monomial,mulFraction_value,powerFraction_value,Fin.prod_univ_succ,coords,digit]

theorem samples_valid (e : Nat) (ys : List Fraction) (hy : ∀ y∈ys,y.2≠0) :
    ∀ s∈samples e ys,s.2.2≠0 := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact hy a.2 (List.of_mem_zip ha).2

theorem terms_valid (x : Input) (hz : ∀ i,(coords x.1.2 i).2≠0)
    (hy : ∀ y∈x.2,y.2≠0) : ∀ t∈terms x,t.2≠0 := by
  intro t ht
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp ht
  exact mul_ne_zero (coefficient_den_ne_zero _ _ (samples_valid _ _ hy)) (monomial_valid _ _ hz)

theorem recover_valid (x : Input) (hz : ∀ i,(coords x.1.2 i).2≠0)
    (hy : ∀ y∈x.2,y.2≠0) : (recover x).2≠0 :=
  GaussianInterpolationRuntime.sumFractions_den_ne_zero _ (terms_valid x hz hy)

#print axioms powerFraction_valid
#print axioms powerFraction_value
#print axioms monomial_valid
#print axioms monomial_value
#print axioms samples_valid
#print axioms terms_valid
#print axioms recover_valid
end SourceCountingReduction.ActualClassedRecovery
