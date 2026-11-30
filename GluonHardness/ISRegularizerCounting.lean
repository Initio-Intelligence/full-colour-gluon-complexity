import GluonHardness.ISRegularizerCountingLocal

/-! Exact extension product for the unchanged regularizer, under the proved
upper bound on the source independent-set size. -/
noncomputable section
namespace SourceCountingReduction.ISRegularizerCounting
open IndependentSetRegularizer
open scoped BigOperators
variable {N M D : Nat} (left right : Fin M → Fin N) (attach : Fin D → Fin N) (K : Nat)

abbrev Base := {s : Fin N → Bool // (∀j,¬(s (left j)=true ∧ s (right j)=true)) ∧
  (∑i,if s i then 1 else 0)=K}
abbrev Local (host : Bool) := {s : Fin 5 → Bool // independent s ∧ size s=2 ∧
  ¬(host=true ∧ s 0=true)}
abbrev Witness := Σ s : Base left right K,(d : Fin D) → Local (s.val (attach d))
abbrev Saturated := {s : Vertex N D → Bool // compiledIndependent left right attach s ∧
  totalSize s=K+2*D}
instance baseFintype : Fintype (Base left right K) := Fintype.ofFinite _
instance localFintype (host : Bool) : Fintype (Local host) := Fintype.ofFinite _
instance saturatedFintype : Fintype (Saturated left right attach K) := Fintype.ofFinite _

def assemble (w : Witness left right attach K) : Vertex N D → Bool :=
  Sum.elim w.1.val (fun da=>(w.2 da.1).val da.2)

theorem assemble_independent (w : Witness left right attach K) :
    compiledIndependent left right attach (assemble left right attach K w) :=
  ⟨w.1.property.1,fun d=>(w.2 d).property.1,fun d=>(w.2 d).property.2.2⟩

theorem assemble_size (w : Witness left right attach K) :
    totalSize (assemble left right attach K w)=K+2*D := by
  rw [totalSize_eq]
  change (∑i,if w.1.val i then 1 else 0)+(∑d,size (w.2 d).val)=_
  rw [w.1.property.2]
  simp only [(fun d=>(w.2 d).property.2.1),Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

variable (bound : ∀s : Fin N → Bool,(∀j,¬(s (left j)=true ∧ s (right j)=true)) →
  (∑i,if s i then 1 else 0)≤K)

include bound

theorem saturated_parts (s : Saturated left right attach K) :
    (∑i : Fin N,if s.val (.inl i) then 1 else 0)=K ∧
      ∀d : Fin D,size (fun a=>s.val (.inr (d,a)))=2 := by
  have hb := bound (fun i=>s.val (.inl i)) s.property.1.1
  have hl (d : Fin D) : size (fun a=>s.val (.inr (d,a)))≤2 :=
    size_le_two _ (s.property.1.2.1 d)
  have hsum : (∑d : Fin D,size (fun a=>s.val (.inr (d,a))))≤2*D := by
    calc
      _ ≤ ∑d : Fin D,(2 : Nat) := Finset.sum_le_sum (fun d _=>hl d)
      _ = _ := by simp [Nat.mul_comm]
  have hs := s.property.2
  rw [totalSize_eq] at hs
  constructor
  · omega
  · have he : (∑d : Fin D,size (fun a=>s.val (.inr (d,a))))=∑d : Fin D,(2 : Nat) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    exact fun d=>(Finset.sum_eq_sum_iff_of_le (fun d _=>hl d)).mp he d (Finset.mem_univ _)

def split (s : Saturated left right attach K) : Witness left right attach K :=
  ⟨⟨fun i=>s.val (.inl i),s.property.1.1,(saturated_parts left right attach K bound s).1⟩,
    fun d=>⟨fun a=>s.val (.inr (d,a)),s.property.1.2.1 d,
      (saturated_parts left right attach K bound s).2 d,s.property.1.2.2 d⟩⟩

def saturatedEquiv : Witness left right attach K ≃ Saturated left right attach K where
  toFun w := ⟨assemble left right attach K w,assemble_independent left right attach K w,
    assemble_size left right attach K w⟩
  invFun := split left right attach K bound
  left_inv w := by
    rcases w with ⟨⟨s,hs⟩,f⟩
    rfl
  right_inv s := by
    apply Subtype.ext
    funext v
    cases v <;> rfl

theorem cardinality : Fintype.card (Saturated left right attach K)=
    ∑s : Base left right K,∏d : Fin D,if s.val (attach d) then 1 else 3 := by
  rw [←Fintype.card_congr (saturatedEquiv left right attach K bound),Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro d hd
  simpa only [Local,Fintype.card_subtype,ISRegularizerCountingLocal.maximumExtensions] using
    ISRegularizerCountingLocal.maximumExtensions_eq (s.val (attach d))

#print axioms cardinality
end SourceCountingReduction.ISRegularizerCounting
