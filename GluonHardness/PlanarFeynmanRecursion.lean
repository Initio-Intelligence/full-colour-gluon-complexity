import GluonHardness.PhysicalPlanarExpansion
noncomputable section
namespace Color.PlanarFeynmanRecursion
open FourGluonSeed (R4)
open TreeComplexAmplitude TreeAmplitudeModel PhysicalColorWordExpansion BinaryTreeOrientations MHVPlaneTrees
open OrderedDiagramSets PhysicalPlanarExpansion OrderedFeynmanCurrents

def P {n} (p : Fin n → R4) (w : List (Fin n)) := (w.map p).sum
def scale (amp : Bool) (v : R4) : ℂ := if amp then 1 else (massSq v)⁻¹

theorem P_append {n} (p : Fin n → R4) (l r : List (Fin n)) : P p (l++r)=P p l+P p r := by simp [P]
theorem P_segment {n} (p : Fin n → R4) (f : ℕ → Fin n) (b k : ℕ) :
    P p (segment f b k)=momentum (p ∘ f) b k := by
  induction k with
  | zero => simp [P,OrderedDiagramSets.segment,momentum]
  | succ k ih => rw [segment_add f b k 1,P_append,ih,segment_single]; simp [P,momentum,Finset.sum_range_succ]

theorem P_tree {n} (p : Fin n → R4) (w : List (Fin n)) {t : BTree n} (ht : t∈planar w) :
    (embed t).momentum p=P p w := by rw [TreePartitions.tree_momentum_sum,embed_labels,(mem_planar ..).mp ht,P]

theorem cubic_addL (p r : R4) (A B C : C4) : cubic p r (A+B) C=cubic p r A C+cubic p r B C := by
  funext i; simp only [cubic,cdot,Pi.add_apply]; ring
theorem cubic_addR (p r : R4) (A B C : C4) : cubic p r A (B+C)=cubic p r A B+cubic p r A C := by
  funext i; simp only [cubic,cdot,Pi.add_apply]; ring
theorem sum_cubic {α β : Type*} (p r : R4) (I : Finset α) (J : Finset β) (F : α → C4) (G : β → C4) :
    (∑ x∈I,∑ y∈J,cubic p r (F x) (G y))=cubic p r (∑ x∈I,F x) (∑ y∈J,G y) := by
  classical
  have hR (B : C4) : (∑ y∈J,cubic p r B (G y))=cubic p r B (∑ y∈J,G y) := by
    induction J using Finset.induction_on with
    | empty => funext i; simp [cubic,cdot]
    | insert y J hy ih => rw [Finset.sum_insert hy,Finset.sum_insert hy,cubic_addR,ih]
  simp_rw [hR]; induction I using Finset.induction_on with
  | empty => funext i; simp [cubic,cdot]
  | insert x I hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx,cubic_addL,ih]

theorem split {n k} (p : Fin n → R4) (ε : Fin n → C4) (w : List (Fin n)) (hw : w.length=k+2)
    (L R : Fin (k+1) → List (Fin n)) (len : ∀ j,(L j).length=j.val+1) (cut : ∀ j,L j++R j=w) (amp : Bool) :
    planarCurrent p ε w amp=scale amp (P p w) • ∑ j : Fin (k+1),
      cubic (P p (L j)) (P p (R j)) (planarCurrent p ε (L j) false) (planarCurrent p ε (R j) false) := by
  unfold planarCurrent
  rw [sum_split w hw L R len cut,Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [←sum_cubic,Finset.smul_sum]; apply Finset.sum_congr rfl; intro l hl
  rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro r hr
  have hm := congrArg (P p) (cut j); rw [P_append] at hm
  cases amp <;> simp only [embed,kinematic,propagator,P_tree p _ hl,P_tree p _ hr,hm,scale,massSq,Complex.ofReal_inv,
    Bool.false_eq_true,ite_false,ite_true,one_smul]

@[simp] theorem single {n} (p : Fin n → R4) (ε : Fin n → C4) (i : Fin n) (amp : Bool) :
    planarCurrent p ε [i] amp=ε i := by simp [planarCurrent,embed,kinematic]

theorem positive {n} (p : Fin n → R4) (ε : Fin n → C4) (f : ℕ → Fin n) (b k : ℕ) :
    planarCurrent p ε (segment f b (k+1)) false=OrderedFeynmanCurrents.current (p ∘ f) (ε ∘ f) b k := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    cases k with
    | zero => simp [OrderedFeynmanCurrents.current]
    | succ k =>
      let L := fun j : Fin (k+1) => segment f b (j.val+1)
      let R := fun j : Fin (k+1) => segment f (b+j.val+1) (k+1-j.val)
      have HC (j : Fin (k+1)) : L j++R j=segment f b (k+2) := by
        dsimp [L,R]; rw [show b+j.val+1=b+(j.val+1) by omega,←segment_add,show j.val+1+(k+1-j.val)=k+2 by omega]
      rw [split p ε _ (by simp) L R (fun j => segment_length ..) HC false,OrderedFeynmanCurrents.current]
      simp only [scale,Bool.false_eq_true,ite_false,P_segment]
      congr 1; unfold sumCuts
      apply Finset.sum_congr rfl; intro j _
      dsimp [L,R]; rw [P_segment,P_segment,ih j.val j.isLt,
        show segment f (b+j.val+1) (k+1-j.val)=segment f (b+j.val+1) (k-j.val+1) by congr 1; omega,
        ih (k-j.val) (by omega)]

theorem mixed {n} (p : Fin n → R4) (ε : Fin n → C4) (a : Fin n) (f : ℕ → Fin n) (k : ℕ) (amp : Bool) :
    planarCurrent p ε (a::segment f 0 (k+1)) amp=
      if amp then mixedSource (p ∘ f) (ε ∘ f) (p a) (ε a) k else mixedCurrent (p ∘ f) (ε ∘ f) (p a) (ε a) k := by
  induction k using Nat.strong_induction_on generalizing amp with
  | ind k ih =>
    let L := fun j : Fin (k+1) => a::segment f 0 j.val
    let R := fun j : Fin (k+1) => segment f j.val (k+1-j.val)
    have hc (j : Fin (k+1)) : L j++R j=a::segment f 0 (k+1) := by
      dsimp [L,R]; congr 1; simpa [Nat.add_sub_of_le (show j.val≤k+1 by omega)] using
        (segment_add f 0 j.val (k+1-j.val)).symm
    have hs := split p ε _ (by simp) L R (fun j => by simp [L]) hc amp
    rw [hs,Fin.sum_univ_succ]
    have he : (cubic (P p (L 0)) (P p (R 0)) (planarCurrent p ε (L 0) false) (planarCurrent p ε (R 0) false)+
        ∑ j : Fin k,cubic (P p (L j.succ)) (P p (R j.succ)) (planarCurrent p ε (L j.succ) false) (planarCurrent p ε (R j.succ) false))=
        mixedSource (p ∘ f) (ε ∘ f) (p a) (ε a) k := by
      unfold mixedSource mixedCuts
      congr 1
      · have hz : OrderedDiagramSets.segment f 0 0=[] := rfl
        simp only [L,R,Fin.val_zero,Nat.sub_zero,hz,single,positive,P_segment]
        simp [P]
      · apply Finset.sum_congr rfl; intro j _
        have hL : P p (L j.succ)=p a+momentum (p ∘ f) 0 (j.val+1) := by
          change p a+P p (segment f 0 (j.val+1))=_; rw [P_segment]
        simp only [hL,L,R,Fin.val_succ,P_segment,ih j.val j.isLt false,Bool.false_eq_true,ite_false]
        rw [show k+1-(j.val+1)=k-j.val by omega,
          show segment f (j.val+1) (k-j.val)=segment f (j.val+1) (k-j.val-1+1) by congr 1; omega,positive]
        exact congrArg (fun z => cubic z _ _ _) hL
    rw [he]
    have hP : P p (a::segment f 0 (k+1))=p a+momentum (p ∘ f) 0 (k+1) := by
      change p a+P p (segment f 0 (k+1))=_; rw [P_segment]
    cases amp <;> simp only [scale,Bool.false_eq_true,ite_false,ite_true,one_smul,hP]
    rw [mixed_relation]

end Color.PlanarFeynmanRecursion
