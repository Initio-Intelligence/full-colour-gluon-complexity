import GluonHardness.FractionWordHeight

namespace Color.LinearFractionHeight
open FractionWordHeight SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime BinaryScatteringPreparation
variable {A : Type} {W : A → ℕ}

def Fits (W : A → ℕ) (f : A → Fraction) := ∃ c : ℕ,∀ x,Bound (c*(W x+1)) (f x)

theorem bounded {f : A → Fraction} {b : ℕ} (h : ∀ x,Bound b (f x)) : Fits W f := by
  refine ⟨b,fun x => mono (h x) (by nlinarith)⟩

theorem finite_range {I : Type} [Fintype I] (f : I → Fraction) (i : A → I) : Fits W (fun x => f (i x)) := by
  classical
  let b (j : I) := (f j).1.natAbs+(f j).2.natAbs
  apply bounded (b:=∑ j,b j)
  intro x
  have h₁ := Finset.single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i x))
  have h₂ := (Nat.lt_two_pow_self (n:=∑ j,b j)).le
  have hh : b (i x)≤2^(∑ j,b j) := h₁.trans h₂
  change _≤_ ∧ _≤_; change (f (i x)).1.natAbs+(f (i x)).2.natAbs≤_ at hh; omega

theorem const (a : Fraction) : Fits W (fun _ => a) := finite_range (fun _ : Unit => a) (fun _ => ())

theorem choose {f g : A → Fraction} (p : A → Bool) (h : Fits W f) (j : Fits W g) :
    Fits W (fun x => if p x then f x else g x) := by
  obtain ⟨c,h⟩ := h; obtain ⟨d,j⟩ := j
  refine ⟨c+d,fun x => ?_⟩
  dsimp only; split
  · exact mono (h x) (Nat.mul_le_mul_right _ (by omega))
  · exact mono (j x) (Nat.mul_le_mul_right _ (by omega))

theorem times {f g : A → Fraction} (h : Fits W f) (j : Fits W g) :
    Fits W (fun x => mulFraction (f x) (g x)) := by
  obtain ⟨c,h⟩ := h; obtain ⟨d,j⟩ := j
  exact ⟨c+d,fun x => by simpa only [Nat.add_mul] using mul (h x) (j x)⟩

private theorem add_size (c d w : ℕ) : c*(w+1)+d*(w+1)+1≤(c+d+1)*(w+1) := by nlinarith

theorem plus {f g : A → Fraction} (h : Fits W f) (j : Fits W g) :
    Fits W (fun x => addFraction (f x) (g x)) := by
  obtain ⟨c,h⟩ := h; obtain ⟨d,j⟩ := j
  exact ⟨c+d+1,fun x => mono (add (h x) (j x)) (add_size ..)⟩

theorem minus {f g : A → Fraction} (h : Fits W f) (j : Fits W g) :
    Fits W (fun x => subFraction (f x) (g x)) := by
  obtain ⟨c,h⟩ := h; obtain ⟨d,j⟩ := j
  exact ⟨c+d+1,fun x => mono (sub (h x) (j x)) (add_size ..)⟩

theorem inverse {f : A → Fraction} (h : Fits W f) : Fits W (fun x => invert (f x)) := by
  obtain ⟨c,h⟩ := h; exact ⟨c,fun x => inv (h x)⟩
theorem opposite {f : A → Fraction} (h : Fits W f) : Fits W (fun x => negative (f x)) := by
  obtain ⟨c,h⟩ := h; exact ⟨c,fun x => neg (h x)⟩

def FitsPair (W : A → ℕ) (f : A → BinaryQuadraticRounding.Pair) :=
  Fits W (fun x => (f x).1) ∧ Fits W (fun x => (f x).2)

theorem pair_const {I : Type} [Fintype I] (f : I → BinaryQuadraticRounding.Pair) (i : A → I) :
    FitsPair W (fun x => f (i x)) := ⟨finite_range (fun j => (f j).1) i,finite_range (fun j => (f j).2) i⟩
theorem pair_add {f g} (h : FitsPair W f) (j : FitsPair W g) :
    FitsPair W (fun x => BinaryVertexWeights.add (f x) (g x)) := ⟨plus h.1 j.1,plus h.2 j.2⟩
theorem pair_scale {f g} (h : Fits W f) (j : FitsPair W g) :
    FitsPair W (fun x => BinaryVertexWeights.scale (f x) (g x)) := ⟨times h j.1,times h j.2⟩

def FitsTriple (W : A → ℕ) (f : A → ScalarProductField.Triple) :=
  ∃ c : ℕ,∀ x,ScalarProductField.Height (c*(W x+1)) (f x)

theorem triple_choose {f g} (p : A → Bool) (h : FitsTriple W f) (j : FitsTriple W g) :
    FitsTriple W (fun x => if p x then f x else g x) := by
  obtain ⟨c,h⟩ := h; obtain ⟨d,j⟩ := j
  have monoT {a b z} (h₁ : ScalarProductField.Height a z) (h₂ : a≤b) : ScalarProductField.Height b z := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) h₂
    exact ⟨h₁.1.trans hh,h₁.2.1.trans hh,h₁.2.2.trans hh⟩
  refine ⟨c+d,fun x => ?_⟩
  dsimp only; split
  · exact monoT (h x) (Nat.mul_le_mul_right _ (by omega))
  · exact monoT (j x) (Nat.mul_le_mul_right _ (by omega))

theorem triple_embed {f} (h : Fits W f) : FitsTriple W (fun x => ScalarProductField.embed (f x)) := by
  obtain ⟨c,h⟩ := h; exact ⟨c,fun x => ⟨(h x).1,Nat.zero_le _,(h x).2⟩⟩
theorem triple_pair {f} (h : FitsPair W f) : FitsTriple W (fun x => ScalarProductField.fromPair (f x)) := by
  obtain ⟨⟨c,h⟩,⟨d,j⟩⟩ := h
  refine ⟨c+d,fun x => ?_⟩
  have h₁ := Nat.mul_le_mul (h x).1 (j x).2
  have h₂ := Nat.mul_le_mul (h x).2 (j x).1
  have h₃ := Nat.mul_le_mul (h x).2 (j x).2
  simp only [ScalarProductField.Height,ScalarProductField.fromPair,Int.natAbs_mul,Nat.add_mul,pow_add]
  exact ⟨h₁,by rwa [Nat.mul_comm (f x).2.1.natAbs],h₃⟩

end Color.LinearFractionHeight
