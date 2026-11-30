import GluonHardness.PhysicalStreamingBounds

namespace Color.ScalarProductMachine
set_option maxHeartbeats 1800000
open Turing.MultiTapeTM ScalarProductField ScalarFactorMachine

theorem encoded_length {b : ℕ} {z : Triple} (hz : Height b z) : (encoding z).length≤7*b+17 := by
  have hi (v : ℤ) (hv : v.natAbs≤2^b) : (encIntBin v).length≤b+2 := by
    rw [length_encIntBin]
    have := Nat.size_le.mpr (show v.natAbs<2^(b+1) by rw [pow_succ]; have := Nat.one_le_two_pow (n:=b); omega)
    omega
  obtain ⟨a,c,d⟩ := hz
  have ha := hi _ a
  have hc := hi _ c
  have hd := hi _ d
  simp only [encoding,length_encPair]; omega

theorem fold_eq (xs : List Triple) (a : Triple) : xs.foldl mul a=mul a (product xs) := by
  induction xs generalizing a with
  | nil => simp [product]
  | cons x xs ih => simp only [List.foldl_cons,ih,product,associative]

theorem product_time : ComputableInPolyTime product (encList encoding) encoding := by
  let size := fun xs : List Triple => ((encList encoding) xs).length
  have hf := ComputableInPolyTime.foldl' (encA:=encoding) (encB:=encoding) (encL:=encList encoding)
    (list:=id) (init:=fun _ : List Triple => ((1,0),1)) (step:=mul)
    (show ComputableInPolyTime id (encList encoding) (encList encoding) by fun_prop)
    (ComputableInPolyTime.const _) mul_time (B:=fun xs => 7*((size xs+2)*size xs)+17)
    (PolyBounded.of_polynomiallyBounded size (bound:=fun t => 7*((t+2)*t)+17) (by fun_prop)) (by
      intro xs i hi
      have hmem (x : Triple) (hx : x∈xs.take i) : Height (size xs) x := by
        have he := length_le_encList_of_mem encoding (List.mem_of_mem_take hx)
        have hh := output_height x
        have ht := Nat.pow_le_pow_right (by decide : 0<2) he
        exact ⟨hh.1.trans ht,hh.2.1.trans ht,hh.2.2.trans ht⟩
      have hh := encoded_length (product_height (xs.take i) (size xs) hmem)
      have hl := (List.length_take_le i xs).trans (hi.trans (length_le_length_encList encoding xs))
      change (encoding ((xs.take i).foldl mul ((1,0),1))).length≤_
      rw [fold_eq,ScalarProductField.one_mul]
      exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left _ hl)) _))
  exact hf.of_enc_eq fun xs => by simp only [id_eq,fold_eq,ScalarProductField.one_mul]

def jobs (x : List Args) := product (x.map evaluate)
def rounded (x : ℕ × List Args) := BinaryQuadraticRounding.approximate x.1 (toPair (jobs x.2))

theorem jobs_time : ComputableInPolyTime jobs (encList argsEnc) encoding := by
  have he := evaluate_time
  exact product_time.comp (show ComputableInPolyTime (List.map evaluate) (encList argsEnc) (encList encoding) by fun_prop)

attribute [local irreducible] jobs BinaryQuadraticRounding.approximate

theorem rounded_time : ComputableInPolyTime rounded (encPair encUnary (encList argsEnc)) encIntBin := by
  exact BinaryQuadraticRounding.approximate_polytime.comp
    ((ComputableInPolyTime.fst _ _).prod (to_time.comp (jobs_time.comp (ComputableInPolyTime.snd _ _))))

end Color.ScalarProductMachine
