import GluonHardness.GeometricQueryBounds

noncomputable section
namespace GeometricHamiltonian.Labels
open Finset Polynomial
variable {m : ℕ} (G : Labels m)

def interpolationBound (M : ℕ) : ℚ := (1+(M+1:ℚ)^2)^M
def weight (M i : ℕ) : ℚ := (Lagrange.basis (range (M+1)) node i).eval (-1)

theorem weight_bound {M i : ℕ} (hi : i<M+1) : |weight M i|≤ interpolationBound M := by
  rw [weight,Lagrange.basis,eval_prod,Finset.abs_prod]
  calc
    _ ≤ ∏ _j∈(range (M+1)).erase i,(1+(M+1:ℚ)^2) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      let z : ℤ := ((i:ℤ)+1)^2-((j:ℤ)+1)^2
      have hz : (z:ℚ)=node i-node j := by simp [z,node]
      have hne : z≠0 := by
        intro h
        have eq := hz
        rw [h,Int.cast_zero] at eq
        exact hji (node_injective (sub_eq_zero.mp eq.symm)).symm
      have habs : (1:ℤ)≤|z| := by have := abs_pos.mpr hne; omega
      have hu : (1:ℚ)≤|node i-node j| := by rw [←hz,←Int.cast_abs]; exact_mod_cast habs
      have hn : 0≤node j := by unfold node; positivity
      have hjm : (j:ℚ)+1≤(M:ℚ)+1 := by exact_mod_cast (by have := mem_range.mp hj; omega : j+1≤M+1)
      have hj₂ : node j≤(M+1:ℚ)^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hjm
      simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,abs_mul,abs_inv]
      rw [abs_of_nonpos (by linarith : -1-node j≤0)]
      have h := mul_le_mul (inv_le_one_of_one_le₀ hu) (show -(-1-node j)≤1+(M+1:ℚ)^2 by linarith)
        (by linarith) (by norm_num)
      simpa using h
    _ = _ := by simp [card_erase_of_mem (mem_range.mpr hi),interpolationBound]

def gain (m : ℕ) : ℚ := ((m.choose 2:ℚ)+1)*interpolationBound (m.choose 2)*
  upper m^(m.choose 2)*queryCeiling m*(step m^(m.choose 2))⁻¹

def requested (m : ℕ) := eta m/(16*gain m)

def reconstruct (answer : ℕ → ℚ) : ℚ :=
  step m^m*(∑ i∈range (m.choose 2+1),
    (G.denominator (step m)).eval (node i)*answer i*weight (m.choose 2) i) /
      (G.denominator (step m)).eval (-1)

theorem exact_reconstruction (hm : 3≤m) :
    G.reconstruct (fun i => kernel (G.point (step m) (i+1)))=step m^m*G.continued (step m) := by
  obtain ⟨ht,htm,htq,_⟩ := parameters m hm
  rw [G.interpolate hm ht htm htq]
  simp [reconstruct,Lagrange.interpolate_apply,eval_finsetSum,weight,div_eq_mul_inv,mul_assoc]

theorem stability (hm : 3≤m) (answer : ℕ → ℚ) {ε : ℚ} (hε : 0≤ε)
    (ha : ∀ i<m.choose 2+1,|answer i-kernel (G.point (step m) (i+1))| ≤
      ε*kernel (G.point (step m) (i+1))) :
    |G.reconstruct answer-step m^m*G.continued (step m)| ≤ gain m*ε := by
  let M := m.choose 2
  let D := fun i => (G.denominator (step m)).eval (node i)
  let v := fun (i : ℕ) => kernel (G.point (step m) (i+1))
  let s := range (M+1)
  let T := fun (a : ℕ → ℚ) i => D i*a i*weight M i
  let f := (G.denominator (step m)).eval (-1)
  obtain ⟨ht,htm,htq,_⟩ := parameters m hm
  have hp : 0≤upper m := by unfold upper; positivity
  have hA : 0≤queryCeiling m := by unfold queryCeiling grid; positivity
  have hV : 0≤ interpolationBound M := by unfold interpolationBound; positivity
  have per (i) (hi : i∈s) :
      |T answer i-T v i| ≤ upper m^M*(ε*queryCeiling m)*interpolationBound M := by
    have hn := mem_range.mp hi
    change |D i*answer i*_-D i*v i*_|≤_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    have h₁ : |D i|≤upper m^M := (G.denominator_bounds hm hn).1
    have h₂ : |answer i-v i|≤ε*queryCeiling m :=
      (ha i hn).trans (mul_le_mul_of_nonneg_left (G.query_bounds hm hn).2 hε)
    exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (pow_nonneg hp _)) (weight_bound hn)
      (abs_nonneg _) (by positivity)
  have hsum :
      |(∑ i∈s,T answer i)-(∑ i∈s,T v i)|≤(M+1:ℚ)*(upper m^M*(ε*queryCeiling m)*interpolationBound M) := by
    rw [←sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa [s] using sum_le_sum per
  have hden : (step m^M)≤|f| := (G.denominator_bounds hm (i:=0) (by omega)).2
  have hfac : |step m^m|≤1 := by
    rw [abs_of_nonneg (pow_nonneg ht.le _)]
    exact pow_le_one₀ ht.le (by linarith)
  rw [←G.exact_reconstruction hm]
  change |step m^m*(∑ i∈s,T answer i)/f-step m^m*(∑ i∈s,T v i)/f|≤_
  rw [←sub_div,←mul_sub,abs_div,abs_mul,div_eq_mul_inv]
  have h := mul_le_mul (mul_le_mul hfac hsum (abs_nonneg _) (by norm_num)) (inv_anti₀ (pow_pos ht _) hden)
    (inv_nonneg.mpr (abs_nonneg _)) (show 0≤1*((M+1:ℚ)*(upper m^M*(ε*queryCeiling m)*interpolationBound M)) by positivity)
  exact h.trans_eq (by dsimp [gain,M]; ring)

theorem accuracy_decides (hm : 3≤m) (answer : ℕ → ℚ)
    (ha : ∀ i<m.choose 2+1,|answer i-kernel (G.point (step m) (i+1))| ≤
      requested m*kernel (G.point (step m) (i+1))) :
    G.hamiltonian ↔ eta m/2<G.reconstruct answer := by
  have hm' : (0:ℚ)<m := by exact_mod_cast (by omega : 0<m)
  have hg : 0<gain m := by unfold gain interpolationBound upper queryCeiling grid step; positivity
  have he : 0≤requested m := by unfold requested eta; positivity
  apply G.dyadic_decides hm
  apply (G.stability hm answer he ha).trans_eq
  unfold requested
  field_simp

end GeometricHamiltonian.Labels
