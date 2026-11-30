import GluonHardness.GeometricHamiltonianCycles

namespace GeometricHamiltonian
open Finset

/-- The two endpoint labels of each edge of a simple bipartite graph. -/
structure Labels (m : ℕ) where
  left : Fin m → Fin m
  right : Fin m → Fin m
  simple : Function.Injective (fun i => (left i,right i))

namespace Labels
variable {m : ℕ} (G : Labels m)

def delta (v : Fin m → Fin m) (e : Pair m) : ℤ := ((v e.1).val:ℤ) - (v e.2).val

def shared (e : Pair m) : Prop := G.left e.1 = G.left e.2 ∨ G.right e.1 = G.right e.2

instance (e : Pair m) : Decidable (G.shared e) := inferInstanceAs (Decidable (_ ∨ _))

def d (t : ℚ) (e : Pair m) : ℚ :=
  (delta G.left e + t*delta G.right e)*(delta G.right e + t*delta G.left e)

def scaleSquare (e : Pair m) : ℚ := (delta G.left e:ℚ)^2+(delta G.right e:ℚ)^2

theorem delta_zero {v : Fin m → Fin m} {e : Pair m} :
    delta v e = 0 ↔ v e.1 = v e.2 := by simp [delta,sub_eq_zero,Fin.ext_iff]

theorem delta_bound (v : Fin m → Fin m) (e : Pair m) :
    |(delta v e : ℚ)| ≤ m := by
  have hi := (v e.1).isLt
  have hj := (v e.2).isLt
  rw [abs_le]
  unfold delta
  push_cast
  have h₁ : ((v e.1).val:ℚ) ≤ m := by exact_mod_cast hi.le
  have h₂ : ((v e.2).val:ℚ) ≤ m := by exact_mod_cast hj.le
  constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) (v e.1).val,Nat.cast_nonneg (α:=ℚ) (v e.2).val]

private theorem one_le_abs {z : ℤ} (hz : z ≠ 0) : (1:ℚ) ≤ |(z:ℚ)| := by
  rw [←Int.cast_abs]; exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr hz; omega)

theorem shared_formula {e : Pair m} (he : e∈pairs m) (hs : G.shared e) (t : ℚ) :
    G.d t e=t*G.scaleSquare e ∧ 1≤G.scaleSquare e ∧ G.scaleSquare e≤(m:ℚ)^2 := by
  have hn : ¬ (delta G.left e=0 ∧ delta G.right e=0) := by
    rintro ⟨ha,hb⟩
    exact ((mem_filter.mp he).2).ne (G.simple (Prod.ext (delta_zero.mp ha) (delta_zero.mp hb)))
  have bounds (v : Fin m → Fin m) (hv : delta v e≠0) :
      1≤(delta v e:ℚ)^2 ∧ (delta v e:ℚ)^2≤(m:ℚ)^2 := by
    have hl := one_le_abs hv
    have hu := delta_bound v e
    constructor
    · nlinarith [sq_abs (delta v e:ℚ),sq_nonneg (|(delta v e:ℚ)|-1)]
    · simpa using (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg m)).mpr hu
  rcases hs with ha|hb
  · have h := delta_zero.mpr ha
    have b := bounds G.right (fun h' => hn ⟨h,h'⟩)
    simp only [d,scaleSquare,h,Int.cast_zero,zero_add,add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]; exact ⟨by ring,b⟩
  · have h := delta_zero.mpr hb
    have b := bounds G.left (fun h' => hn ⟨h',h⟩)
    simp only [d,scaleSquare,h,Int.cast_zero,zero_add,add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]; exact ⟨by ring,b⟩

theorem nonshared_bound {e : Pair m} (hs : ¬G.shared e) {t : ℚ}
    (ht : 0<t) (htm : t*m ≤ 1/2) : 1/4 ≤ |G.d t e| := by
  have factor (v w : Fin m → Fin m) (hv : v e.1≠v e.2) :
      1/2 ≤ |(delta v e:ℚ)+t*delta w e| := by
    have h₁ := one_le_abs (fun h => hv (delta_zero.mp h))
    have h₂ := mul_le_mul_of_nonneg_left (delta_bound w e) ht.le
    have h₃ := abs_sub ((delta v e:ℚ)+t*delta w e) (t*delta w e)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos ht] at h₃
    linarith
  have h := mul_le_mul (factor G.left G.right (fun h => hs (Or.inl h)))
    (factor G.right G.left (fun h => hs (Or.inr h))) (by norm_num) (abs_nonneg _)
  rw [d,abs_mul]; linarith

theorem abs_d_lower {e : Pair m} (he : e∈pairs m) {t : ℚ}
    (ht : 0<t) (htm : t*m≤1/2) (htq : t≤1/4) : t ≤ |G.d t e| := by
  by_cases hs : G.shared e
  · obtain ⟨hd,h₁,_⟩ := G.shared_formula he hs t
    rw [hd,abs_of_nonneg (mul_nonneg ht.le (by linarith))]
    exact le_mul_of_one_le_right ht.le h₁
  · exact htq.trans (G.nonshared_bound hs ht htm)

end Labels
end GeometricHamiltonian
