import GluonHardness.InclusiveScalarMonomials
import GluonHardness.DiagramCounter

namespace Color.ScalarTermCounter
open FourGluonSeed TreeAmplitudeModel TreePartitions TreeScalarMonomials InclusiveScalarMonomials
open SeparableTreeVertices

def width {n : ℕ} : Tree n → ℕ
  | .leaf _ => 1
  | .cubic t u => 32*(32*(width t*width u))
  | .quartic t u v => 32*(32*(32*(width t*(width u*width v))))

theorem width_eq {n : ℕ} (t : Tree n) : width t=32^slots t := by
  induction t <;> simp_all [width,slots,pow_add] <;> ring

def components : Component ≃ Fin 32 := finProdFinEquiv

def combine {A B : Type} {a b : ℕ} (x : A ≃ Fin a) (y : B ≃ Fin b) : A×B ≃ Fin (a*b) :=
  (x.prodCongr y).trans finProdFinEquiv

def address {n : ℕ} : (t : Tree n) → Assignment t ≃ Fin (width t)
  | .leaf _ => (show Unit ≃ Fin 1 from ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim _ _⟩)
  | .cubic t u => combine components (combine components (combine (address t) (address u)))
  | .quartic t u v => combine components (combine components (combine components
      (combine (address t) (combine (address u) (address v)))))

def capacity (n : ℕ) := 32^(2*n)
def limit {n} (r : Fin n) := (n+3)^(2*(Finset.univ.erase r).card)*4*capacity n

def encode {n} (r : Fin n) (j : Term r) :=
  (DiagramCounter.code j.1.val*4+j.2.1.val)*capacity n+(address j.1.val j.2.2).val

theorem width_le {n} {S : Finset (Fin n)} (t : Diagram S) : width t.val≤capacity n := by
  have hd := (mem_diagrams _ _).mp t.property
  have hs : t.val.leaves.length=S.card :=
    (List.toFinset_card_of_nodup hd.2.1).symm.trans (congrArg Finset.card hd.2.2)
  have hS : S.card≤n := by simpa using S.card_le_univ
  have ht := slots_bound t.val
  rw [width_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem encode_lt {n} (r : Fin n) (j : Term r) : encode r j<limit r := by
  let S := Finset.univ.erase r
  have hd := DiagramCounter.code_bound S j.1
  have ha := (address j.1.val j.2.2).isLt.trans_le (width_le j.1)
  have h : DiagramCounter.code j.1.val*4+j.2.1.val+1≤(n+3)^(2*S.card)*4 := by
    have := j.2.1.isLt; omega
  have hh := Nat.mul_le_mul_right (capacity n) h
  simp only [Nat.add_mul,Nat.one_mul] at hh
  unfold encode limit; dsimp only [S] at hh; simp only [Nat.add_mul]; omega

def decode {n} (r : Fin n) (x : ℕ) : Option (Term r) :=
  let S := Finset.univ.erase r
  let b := capacity n
  let d := x/b/4
  match h : DiagramCounter.decode S d with
  | none => none
  | some t =>
    if ha : x%b<width t then
      some ⟨⟨t,((DiagramCounter.valid S d t).mp h).1⟩,⟨x/b%4,Nat.mod_lt _ (by decide)⟩,
        (address t).symm ⟨x%b,ha⟩⟩
    else none

theorem decode_encode {n} (r : Fin n) (j : Term r) : decode r (encode r j)=some j := by
  obtain ⟨d,μ,s⟩ := j
  let z := (address d.val s).val
  have hz : z<capacity n := (address d.val s).isLt.trans_le (width_le d)
  have hb : 0<capacity n := by unfold capacity; positivity
  have hdiv : encode r ⟨d,μ,s⟩/capacity n=DiagramCounter.code d.val*4+μ.val := by
    change (_*capacity n+z)/capacity n=_
    rw [Nat.mul_comm _ (capacity n),Nat.mul_add_div hb,Nat.div_eq_of_lt hz,Nat.add_zero]
  have hmod : encode r ⟨d,μ,s⟩%capacity n=z := by
    change (_*capacity n+z)%capacity n=_
    rw [Nat.mul_comm _ (capacity n),Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
  have h4 : (DiagramCounter.code d.val*4+μ.val)/4=DiagramCounter.code d.val := by
    rw [Nat.mul_comm _ 4,Nat.mul_add_div (by decide : 0<4),Nat.div_eq_of_lt μ.isLt,Nat.add_zero]
  have hd : DiagramCounter.decode (Finset.univ.erase r) (encode r ⟨d,μ,s⟩/capacity n/4)=some d.val := by
    rw [hdiv,h4]; exact DiagramCounter.decodes _ d
  obtain ⟨t,ht⟩ := d
  dsimp only [decode]
  split
  · rename_i he; rw [hd] at he; contradiction
  · rename_i u he
    have hh := Option.some.inj (he.symm.trans hd)
    subst u
    simp only [hmod,z,dif_pos (address t s).isLt,Equiv.symm_apply_apply,hdiv,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt μ.isLt]
    congr 3 <;> first | exact (address t).symm_apply_apply s | apply Fin.ext; simp [hdiv,μ.isLt]

theorem encode_decode {n} (r : Fin n) (x : ℕ) (j : Term r) (hj : decode r x=some j) :
    encode r j=x := by
  dsimp only [decode] at hj
  split at hj
  · contradiction
  · rename_i t ht
    split at hj
    · cases hj
      have hc := ((DiagramCounter.valid _ _ _).mp ht).2
      simp only [encode,Equiv.apply_symm_apply,hc]
      have h₁ := Nat.mod_add_div (x/capacity n) 4
      have h₂ := Nat.mod_add_div x (capacity n)
      rw [Nat.mul_comm 4, Nat.add_comm] at h₁
      rw [h₁,Nat.mul_comm, Nat.add_comm]
      exact h₂
    · contradiction

theorem valid_iff {n} (r : Fin n) (x : ℕ) (j : Term r) :
    decode r x=some j ↔ x=encode r j := ⟨fun h => (encode_decode r x j h).symm,fun h => h ▸ decode_encode r j⟩

/-- Semantic enumeration identity for a counter scan with one live term at a time. -/
theorem scan_sum {n} (r : Fin n) {A : Type} [AddCommMonoid A] (f : Term r → A) :
    (∑ x ∈ Finset.range (limit r),(decode r x).elim 0 f)=∑ j,f j := by
  classical
  have one (x) : (decode r x).elim 0 f=∑ j : Term r,if x=encode r j then f j else 0 := by
    cases h : decode r x with
    | none =>
      simp only [Option.elim_none]
      symm; apply Finset.sum_eq_zero; intro j _
      exact if_neg (fun hj => by rw [(valid_iff r x j).mpr hj] at h; contradiction)
    | some j =>
      simp only [Option.elim_some]
      rw [Finset.sum_eq_single j]
      · simp [(valid_iff r x j).mp h]
      · intro k _ hk
        exact if_neg (fun he => hk (Option.some.inj (((valid_iff r x k).mpr he).symm.trans h)))
      · simp
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp [encode_lt r j]

end Color.ScalarTermCounter
