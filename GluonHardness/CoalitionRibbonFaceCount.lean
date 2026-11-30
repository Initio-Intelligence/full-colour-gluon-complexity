import GluonHardness.CoalitionRibbonFaces

/-! Actual face quotient decomposition of the global splice. -/
noncomputable section
namespace CoalitionRibbonSplice
open Color.MedialNetwork Color.RibbonEuler CombinatorialMap.EdgeInsertion
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def wheelFace : Equiv.Perm (Fin 26) := (pairFlip 13).trans wheelPermutation.symm
def chainFace : Equiv.Perm (Fin 74) := (pairFlip 37).trans reversedChainPermutation.symm

def wheelClass : Fin 26 → Fin 7 ⊕ (Fin 3 × Bool) := ![.inl 0,.inl 1,.inl 2,.inl 0,.inl 3,.inl 2,.inl 4,.inl 3,.inl 5,.inl 4,.inl 6,.inl 5,.inl 0,.inr (0,false),.inl 2,.inr (1,true),.inl 3,.inr (1,false),.inl 4,.inr (2,true),.inl 5,.inr (2,false),.inl 6,.inr (0,true),.inl 1,.inl 6]
def wheelRep : Fin 7 → Fin 26 := ![0,1,2,4,6,8,10]
def wheelDistance : Fin 26 → Nat := ![0,0,0,2,0,2,0,2,0,2,0,2,1,0,1,0,1,0,1,0,1,0,1,0,1,2]

theorem wheel_rep_class : ∀ f,wheelClass (wheelRep f)=.inl f := by decide +kernel
theorem wheel_internal_step : ∀ i f,wheelClass i=.inl f →
    wheelClass (wheelFace i)=.inl f ∧ wheelRole (wheelFace i)=none := by decide +kernel
theorem wheel_internal_reach : ∀ i f,wheelClass i=.inl f →
    (wheelFace^(wheelDistance i)) (wheelRep f)=i := by decide +kernel

def chainClass : Fin 74 → Fin 24 ⊕ (Fin 2 × Fin 4) := ![.inl 0,.inl 1,.inl 2,.inl 1,.inl 2,.inl 3,.inl 4,.inl 3,.inl 5,.inl 4,.inl 6,.inl 7,.inl 1,.inl 3,.inl 8,.inl 2,.inl 8,.inl 5,.inl 4,.inr (1,3),.inr (0,1),.inl 8,.inr (0,0),.inl 0,.inl 5,.inl 6,.inl 7,.inl 9,.inl 10,.inl 9,.inl 10,.inl 11,.inl 12,.inl 11,.inl 13,.inl 12,.inl 13,.inl 14,.inl 9,.inl 11,.inl 15,.inl 10,.inl 15,.inl 13,.inl 12,.inr (1,2),.inr (0,2),.inl 15,.inl 16,.inl 17,.inl 18,.inl 17,.inl 18,.inl 19,.inl 20,.inl 19,.inl 21,.inl 20,.inl 22,.inr (1,0),.inl 17,.inl 19,.inl 23,.inl 18,.inl 23,.inl 21,.inl 20,.inr (1,1),.inr (0,3),.inl 23,.inl 14,.inl 16,.inl 21,.inl 22]
def chainRep : Fin 24 → Fin 74 := ![0,1,2,5,6,8,10,11,14,27,28,31,32,34,37,40,48,49,50,53,54,56,58,62]
def chainDistance : Fin 74 → Nat := ![0,0,0,2,1,0,0,2,0,2,0,0,1,1,0,2,1,2,1,0,0,2,0,1,1,1,1,0,0,2,1,0,0,2,0,2,1,0,1,1,0,2,1,2,1,0,0,2,0,0,0,2,1,0,0,2,0,2,0,0,1,1,0,2,1,2,1,0,0,2,1,1,1,1]

theorem chain_rep_class : ∀ f,chainClass (chainRep f)=.inl f := by decide +kernel
theorem chain_internal_step : ∀ i f,chainClass i=.inl f →
    chainClass (chainFace i)=.inl f ∧ chainRole (chainFace i)=none := by decide +kernel
theorem chain_internal_reach : ∀ i f,chainClass i=.inl f →
    (chainFace^(chainDistance i)) (chainRep f)=i := by decide +kernel

theorem wheel_external_spec : ∀ i p b,wheelClass i=.inr (p,b) →
    i=if b then wheelCode p else middleCode p := by decide +kernel
theorem chain_external_spec : ∀ i s r,chainClass i=.inr (s,r) →
    i=![frontCode s,backCode s,midOneCode s,midTwoCode s] r := by decide +kernel
@[simp] theorem wheelClass_cut : ∀ p,wheelClass (wheelCode p)=.inr (p,true) := by decide +kernel
@[simp] theorem wheelClass_middle : ∀ p,wheelClass (middleCode p)=.inr (p,false) := by decide +kernel
@[simp] theorem chainClass_front : ∀ s,chainClass (frontCode s)=.inr (s,0) := by decide +kernel
@[simp] theorem chainClass_back : ∀ s,chainClass (backCode s)=.inr (s,1) := by decide +kernel
@[simp] theorem chainClass_midOne : ∀ s,chainClass (midOneCode s)=.inr (s,2) := by decide +kernel
@[simp] theorem chainClass_midTwo : ∀ s,chainClass (midTwoCode s)=.inr (s,3) := by decide +kernel

theorem wheel_internal_boundary {N M : Nat} (ι : Incidence N M) (v : Fin N)
    (i : Fin 26) (f : Fin 7) (h : wheelClass i=.inl f) :
    boundary ι (.inl (v,i))=.inl (v,wheelFace i) := by
  rw [boundary_apply]
  change unsplice ι (.inl (v,wheelFace i))=_
  simp [unsplice,(wheel_internal_step i f h).2]

theorem chain_internal_boundary {N M : Nat} (ι : Incidence N M) (e : Fin M)
    (i : Fin 74) (f : Fin 24) (h : chainClass i=.inl f) :
    boundary ι (.inr (e,i))=.inr (e,chainFace i) := by
  rw [boundary_apply]
  change unsplice ι (.inr (e,chainFace i))=_
  simp [unsplice,(chain_internal_step i f h).2]

theorem wheel_internal_power {N M : Nat} (ι : Incidence N M) (v : Fin N)
    (k : Nat) (i : Fin 26) (f : Fin 7) (h : wheelClass i=.inl f) :
    ((boundary ι)^k) (.inl (v,i))=.inl (v,(wheelFace^k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,wheel_internal_boundary ι v i f h,
      ih _ (wheel_internal_step i f h).1,pow_succ,Equiv.Perm.mul_apply]

theorem chain_internal_power {N M : Nat} (ι : Incidence N M) (e : Fin M)
    (k : Nat) (i : Fin 74) (f : Fin 24) (h : chainClass i=.inl f) :
    ((boundary ι)^k) (.inr (e,i))=.inr (e,(chainFace^k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,chain_internal_boundary ι e i f h,
      ih _ (chain_internal_step i f h).1,pow_succ,Equiv.Perm.mul_apply]

abbrev SourceFace {N M : Nat} (ι : Incidence N M) :=
  Quotient (Equiv.Perm.SameCycle.setoid (sourceBoundary ι))
abbrev FaceTarget {N M : Nat} (ι : Incidence N M) :=
  (Fin N × Fin 7) ⊕ ((Fin M × Fin 24) ⊕ (Dart M ⊕ SourceFace ι))

def gapTag {N M : Nat} (ι : Incidence N M) (d : Dart M) : FaceTarget ι := .inr (.inr (.inl d))
def sourceTag {N M : Nat} (ι : Incidence N M) (d : Dart M) : FaceTarget ι :=
  .inr (.inr (.inr (Quotient.mk _ d)))

def faceLabel {N M : Nat} (ι : Incidence N M) : ExpandedDart N M → FaceTarget ι
  | .inl (v,i) => match wheelClass i with
    | .inl f => .inl (v,f)
    | .inr (p,false) => gapTag ι (ι.symm (v,p))
    | .inr (p,true) => gapTag ι (ι.symm ((shift N).symm (v,p)))
  | .inr (e,i) => match chainClass i with
    | .inl f => .inr (.inl (e,f))
    | .inr (s,r) => if r=0 then gapTag ι (e,s) else sourceTag ι (e,s)

@[simp] theorem faceLabel_front {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    faceLabel ι (front d)=gapTag ι d := by simp [front,faceLabel]
@[simp] theorem faceLabel_back {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    faceLabel ι (back d)=sourceTag ι d := by simp [back,faceLabel]
@[simp] theorem faceLabel_midOne {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    faceLabel ι (midOne d)=sourceTag ι d := by simp [midOne,faceLabel]
@[simp] theorem faceLabel_midTwo {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    faceLabel ι (midTwo d)=sourceTag ι d := by simp [midTwo,faceLabel]
@[simp] theorem faceLabel_wheelCut {N M : Nat} (ι : Incidence N M) (q : Fin N × Fin 3) :
    faceLabel ι (wheelCut q)=gapTag ι (ι.symm ((shift N).symm q)) := by simp [wheelCut,faceLabel]
@[simp] theorem faceLabel_gapMiddle {N M : Nat} (ι : Incidence N M) (q : Fin N × Fin 3) :
    faceLabel ι (gapMiddle q)=gapTag ι (ι.symm q) := by simp [gapMiddle,faceLabel]

@[simp] theorem sourceTag_step {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    sourceTag ι (sourceBoundary ι d)=sourceTag ι d := by
  apply congrArg (fun q : SourceFace ι => Sum.inr (Sum.inr (Sum.inr q)))
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ d))

@[simp] theorem boundary_cut {N M : Nat} (ι : Incidence N M) (q : Fin N × Fin 3) :
    boundary ι (wheelCut q)=gapMiddle ((shift N).symm q) := by
  simpa using boundary_wheel ι ((shift N).symm q)

theorem faceLabel_step {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    faceLabel ι (boundary ι d)=faceLabel ι d := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · cases h : wheelClass i with
    | inl f =>
      rw [wheel_internal_boundary ι v i f h]
      simp [faceLabel,h,(wheel_internal_step i f h).1]
    | inr p =>
      rcases p with ⟨p,b⟩
      have hh := wheel_external_spec i p b h
      cases b
      · simp only [Bool.false_eq_true,ite_false] at hh
        subst i
        change faceLabel ι (boundary ι (gapMiddle (v,p)))=faceLabel ι (gapMiddle (v,p))
        simp
      · simp only [ite_true] at hh
        subst i
        change faceLabel ι (boundary ι (wheelCut (v,p)))=faceLabel ι (wheelCut (v,p))
        simp
  · cases h : chainClass i with
    | inl f =>
      rw [chain_internal_boundary ι e i f h]
      simp [faceLabel,h,(chain_internal_step i f h).1]
    | inr p =>
      rcases p with ⟨s,r⟩
      have hh := chain_external_spec i s r h
      fin_cases r
      · subst i
        change faceLabel ι (boundary ι (front (e,s)))=faceLabel ι (front (e,s))
        simp
      · subst i
        change faceLabel ι (boundary ι (back (e,s)))=faceLabel ι (back (e,s))
        simp
      · subst i
        change faceLabel ι (boundary ι (midOne (e,s)))=faceLabel ι (midOne (e,s))
        simp
      · subst i
        change faceLabel ι (boundary ι (midTwo (e,s)))=faceLabel ι (midTwo (e,s))
        simp

def faceRepresentative {N M : Nat} (ι : Incidence N M) : FaceTarget ι → ExpandedDart N M
  | .inl (v,f) => .inl (v,wheelRep f)
  | .inr (.inl (e,f)) => .inr (e,chainRep f)
  | .inr (.inr (.inl d)) => front d
  | .inr (.inr (.inr q)) => back q.out

theorem faceRepresentative_label {N M : Nat} (ι : Incidence N M) (q : FaceTarget ι) :
    faceLabel ι (faceRepresentative ι q)=q := by
  rcases q with ⟨v,f⟩ | ⟨e,f⟩ | d | q
  · simp [faceRepresentative,faceLabel,wheel_rep_class]
  · simp [faceRepresentative,faceLabel,chain_rep_class]
  · exact faceLabel_front ι d
  · simp [faceRepresentative,faceLabel_back,sourceTag,Quotient.out_eq]

theorem sourceSameCycle {N M : Nat} (ι : Incidence N M) (d e : Dart M)
    (h : (sourceBoundary ι).SameCycle d e) : (boundary ι).SameCycle (back d) (back e) := by
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  have hp : ((boundary ι)^(3*k)) (back d)=back e := by rw [boundary_source_iterate,hk]
  have hs : (boundary ι).SameCycle (back d) (((boundary ι)^(3*k)) (back d)) :=
    (Equiv.Perm.SameCycle.refl _ _).pow_right
  simpa only [hp] using hs

theorem representative_front {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι (front d))) (front d) := by
  simpa only [faceLabel_front,faceRepresentative,gapTag] using (Equiv.Perm.SameCycle.refl (boundary ι) (front d))

theorem representative_back {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι (back d))) (back d) := by
  rw [faceLabel_back]
  change (boundary ι).SameCycle (back ((Quotient.mk _ d : SourceFace ι).out)) (back d)
  apply sourceSameCycle
  exact @Quotient.exact _ (Equiv.Perm.SameCycle.setoid (sourceBoundary ι)) _ _
    (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid (sourceBoundary ι)) d))

theorem representative_midOne {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι (midOne d))) (midOne d) := by
  have h := Equiv.Perm.sameCycle_apply_right.mpr (representative_back ι d)
  simpa only [boundary_back,faceLabel_back,faceLabel_midOne] using h

theorem representative_midTwo {N M : Nat} (ι : Incidence N M) (d : Dart M) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι (midTwo d))) (midTwo d) := by
  have h := Equiv.Perm.sameCycle_apply_right.mpr (representative_midOne ι d)
  simpa only [boundary_midOne,faceLabel_midOne,faceLabel_midTwo] using h

theorem representative_wheelCut {N M : Nat} (ι : Incidence N M) (q : Fin N × Fin 3) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι (wheelCut q))) (wheelCut q) := by
  have h := Equiv.Perm.sameCycle_apply_right.mpr (representative_front ι (ι.symm ((shift N).symm q)))
  simpa only [boundary_front,Equiv.apply_symm_apply,faceLabel_front,faceLabel_wheelCut] using h

theorem representative_gapMiddle {N M : Nat} (ι : Incidence N M) (q : Fin N × Fin 3) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι (gapMiddle q))) (gapMiddle q) := by
  have h := Equiv.Perm.sameCycle_apply_right.mpr (representative_wheelCut ι (shift N q))
  simpa only [boundary_wheel,Equiv.symm_apply_apply,faceLabel_wheelCut,faceLabel_gapMiddle] using h

theorem faceRepresentative_reaches {N M : Nat} (ι : Incidence N M) (d : ExpandedDart N M) :
    (boundary ι).SameCycle (faceRepresentative ι (faceLabel ι d)) d := by
  rcases d with ⟨v,i⟩ | ⟨e,i⟩
  · cases h : wheelClass i with
    | inl f =>
      have hp : ((boundary ι)^(wheelDistance i)) (.inl (v,wheelRep f))=.inl (v,i) := by
        rw [wheel_internal_power ι v _ _ f (wheel_rep_class f),wheel_internal_reach i f h]
      have hs : (boundary ι).SameCycle (.inl (v,wheelRep f))
          (((boundary ι)^(wheelDistance i)) (.inl (v,wheelRep f))) := (Equiv.Perm.SameCycle.refl _ _).pow_right
      simpa only [hp,faceLabel,h,faceRepresentative] using hs
    | inr p =>
      rcases p with ⟨p,b⟩
      have hh := wheel_external_spec i p b h
      cases b
      · simp only [Bool.false_eq_true,ite_false] at hh
        subst i
        exact representative_gapMiddle ι (v,p)
      · simp only [ite_true] at hh
        subst i
        exact representative_wheelCut ι (v,p)
  · cases h : chainClass i with
    | inl f =>
      have hp : ((boundary ι)^(chainDistance i)) (.inr (e,chainRep f))=.inr (e,i) := by
        rw [chain_internal_power ι e _ _ f (chain_rep_class f),chain_internal_reach i f h]
      have hs : (boundary ι).SameCycle (.inr (e,chainRep f))
          (((boundary ι)^(chainDistance i)) (.inr (e,chainRep f))) := (Equiv.Perm.SameCycle.refl _ _).pow_right
      simpa only [hp,faceLabel,h,faceRepresentative] using hs
    | inr p =>
      rcases p with ⟨s,r⟩
      have hh := chain_external_spec i s r h
      fin_cases r
      · subst i
        exact representative_front ι (e,s)
      · subst i
        exact representative_back ι (e,s)
      · subst i
        exact representative_midOne ι (e,s)
      · subst i
        exact representative_midTwo ι (e,s)

def faceEquiv {N M : Nat} (ι : Incidence N M) :
    Quotient (Equiv.Perm.SameCycle.setoid (boundary ι)) ≃ FaceTarget ι where
  toFun := Quotient.lift (faceLabel ι) (by
    intro x y h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,faceLabel_step,ih])
  invFun q := Quotient.mk _ (faceRepresentative ι q)
  left_inv q := by
    induction q using Quotient.ind with
    | _ d => exact Quotient.sound (faceRepresentative_reaches ι d)
  right_inv q := faceRepresentative_label ι q

theorem face_count {N M : Nat} (ι : Incidence N M) :
    orbitCount (boundary ι)=7*N+26*M+orbitCount (sourceBoundary ι) := by
  have h := Fintype.card_congr (faceEquiv ι)
  simp only [FaceTarget,SourceFace,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  change orbitCount (boundary ι)=N*7+(M*24+(M*2+orbitCount (sourceBoundary ι))) at h
  omega

#print axioms faceEquiv
#print axioms face_count

#print axioms faceLabel_step

#print axioms wheel_internal_power
#print axioms chain_internal_power
end CoalitionRibbonSplice
