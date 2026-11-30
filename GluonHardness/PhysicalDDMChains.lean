import GluonHardness.PhysicalTreeColorSupport

noncomputable section
namespace Color.PhysicalDDMChains
open FourGluonSeed TreeComplexAmplitude PhysicalColorLieWords PhysicalColorWordExpansion
open PhysicalTreeColorExpansion PhysicalTreeColorSupport PhysicalSeparatedVertices ProjectedColorChain
open TreeAmplitudeModel DDMColorContraction
open scoped Matrix

def sumWords {α} (W : Words α) (F : List α → ℂ) := (W.map fun z => z.1*F z.2).sum
def rawChain {n} (c : Fin n → ColorIndex) (a r : Fin n) (w : List (Fin n)) :=
  (w.map (rightGen ∘ c)).prod (c a) (c r)

theorem matrix_entry {α} (c : α → ColorIndex) (W : Words α) (i j : ColorIndex) :
    matrices c W i j=sumWords W (fun w => (w.map (rightGen ∘ c)).prod i j) := by
  induction W with
  | nil => simp [matrices,sumWords]
  | cons z W ih =>
    simp only [matrices,sumWords,List.map_cons,List.sum_cons,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at *
    rw [ih]

theorem row_basis (i : ColorIndex) (M : Matrix ColorIndex ColorIndex ℂ) (j : ColorIndex) :
    (basis i ᵥ* M) j=M i j := by simp [basis,Matrix.vecMul,dotProduct,ite_mul]

theorem color_chain {n} (c : Fin n → ColorIndex) (a r : Fin n) (s : Shape (Fin n)) (ha : a∈labels s) :
    color c s (c r)=sumWords (anchored a s) (rawChain c a r) := by
  rw [chain c a s ha,row_basis,matrix_entry]; rfl

def phase (n : ℕ) := -(Complex.I^(n-3))
def reweight {α} (k : ℂ) (W : Words α) : Words α := W.map (fun z => (k*z.1,z.2))

theorem sum_reweight {α} (k : ℂ) (W : Words α) (F : List α → ℂ) :
    sumWords (reweight k W) F=k*sumWords W F := by
  induction W with
  | nil => simp [sumWords,reweight]
  | cons z W ih => simp only [sumWords,reweight,List.map_cons,List.sum_cons,mul_add,mul_assoc] at *; rw [ih]

def termsFor {n} (p : Fin n → R4) (ε : Fin n → C4) (r a : Fin n) (t : TreeAmplitudeModel.Tree n) : Words (Fin n) :=
  (terms p ε t true).flatMap (fun x => reweight (cdot (ε r) x.2) (anchored a x.1))

theorem sum_flat {α β} (xs : List β) (g : β → Words α) (F : List α → ℂ) :
    sumWords (xs.flatMap g) F=(xs.map (fun x => sumWords (g x) F)).sum := by
  induction xs <;> simp_all [sumWords]

private theorem summed_dot {α} (A : C4) (i : ColorIndex) (xs : List α) (G : α → CCurrent) :
    cdot A ((xs.map G).sum i)=(xs.map (fun x => cdot A (G x i))).sum := by
  induction xs with
  | nil => simp [cdot]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    rw [←ih]; simp only [cdot,Pi.add_apply]; ring

private theorem dot_pure (A B : C4) (k : ℂ) : cdot A (k • B)=cdot A B*k := by
  simp only [cdot,Pi.smul_apply,smul_eq_mul]; ring

theorem per_tree {n} (c : Fin n → ColorIndex) (p : Fin n → R4) (ε : Fin n → C4) (a r : Fin n)
    (t : TreeAmplitudeModel.Tree n) (ha : a∈t.leaves) :
    cdot (ε r) (amputated p ε c t (c r))=sumWords (termsFor p ε r a t) (rawChain c a r) := by
  have he := correctness p ε c t true
  simp only [ite_true] at he
  rw [←he,total,summed_dot,termsFor,sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left; intro x hx
  rw [sum_reweight,←color_chain c a r _ ((all_terms p ε t true x hx).mem_iff.mpr ha)]
  exact dot_pure _ _ _

def compiled {n} (p : Fin n → R4) (ε : Fin n → C4) (r a : Fin n) : Words (Fin n) :=
  reweight (phase n) ((diagrams (Finset.univ.erase r)).toList.flatMap (termsFor p ε r a))

theorem amplitude {n} (c : Fin n → ColorIndex) (p : Fin n → R4) (ε : Fin n → C4)
    (a r : Fin n) (har : a≠r) :
    complexAmplitude p ε c r=sumWords (compiled p ε r a) (rawChain c a r) := by
  have ha (t : TreeAmplitudeModel.Tree n) (ht : t∈diagrams (Finset.univ.erase r)) : a∈t.leaves := by
    have hh := (mem_diagrams _ _).mp ht
    rw [←List.mem_toFinset,hh.2.2]; simp [har]
  unfold complexAmplitude compiled totalCurrent
  rw [sum_reweight,sum_flat,Finset.sum_map_toList]
  congr 1
  have hs : ∀ S : Finset (TreeAmplitudeModel.Tree n),
      cdot (ε r) ((∑ t ∈ S,amputated p ε c t) (c r))=∑ t ∈ S,cdot (ε r) (amputated p ε c t (c r)) := by
    intro S
    rw [←Finset.sum_map_toList,←Finset.sum_map_toList]; exact summed_dot _ _ _ _
  rw [hs]
  exact Finset.sum_congr rfl (fun t ht => per_tree c p ε a r t (ha t ht))

theorem word_support {n} (p : Fin n → R4) (ε : Fin n → C4) (a r : Fin n) (har : a≠r)
    (z : ℂ×List (Fin n)) (hz : z∈compiled p ε r a) :
    z.2.Nodup ∧ z.2.toFinset=(Finset.univ.erase r).erase a := by
  obtain ⟨u,hu,hzu⟩ := List.mem_map.mp hz
  obtain ⟨t,ht,hu'⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hx,hu''⟩ := List.mem_flatMap.mp hu'
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hu''
  have ht' := (mem_diagrams _ _).mp (Finset.mem_toList.mp ht)
  have hax : a∈labels x.1 := (all_terms p ε t true x hx).mem_iff.mpr (by rw [←List.mem_toFinset,ht'.2.2]; simp [har])
  have hperm := (perm_anchored a x.1 hax hy).trans (all_terms p ε t true x hx)
  have hn := hperm.nodup_iff.mpr ht'.2.1
  have hz' : z.2=y.2 := by rw [←hzu,←he]
  rw [hz']; refine ⟨(List.nodup_cons.mp hn).2,?_⟩
  have heq : (a::y.2).toFinset=t.leaves.toFinset := by ext i; simpa only [List.mem_toFinset] using (hperm.mem_iff (a:=i))
  have hset := heq.trans ht'.2.2
  rw [←hset,List.toFinset_cons,Finset.erase_insert (by simpa using (List.nodup_cons.mp hn).1)]

end Color.PhysicalDDMChains
