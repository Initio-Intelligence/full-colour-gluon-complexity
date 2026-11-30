import GluonHardness.MHVOrderKinematics

noncomputable section
namespace Color.PhysicalParkeTaylor
open FourGluonSeed (R4 dot)
open PhysicalHelicitySpinors RealOrderedParkeTaylor MHVOrderKinematics TreeComplexAmplitude
open SpinorEikonal MHVPlaneTrees PhysicalPlanarExpansion PlanarFeynmanRecursion OrderedDiagramSets
open ProjectedColorChain PhysicalDDMChains
variable {n : ℕ}

def wave (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ) (a r i : Fin n) :=
  if i=a then signedMinus (e i) (u r) (u i) else if i=r then signedMinus (e i) (u a) (u i)
  else signedPlus (e i) (u a) (u i)
def reference (u : Fin n → RealNullSpinors.Spinor) (a r i : Fin n) := if i=a then u r else u a
def basis (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ) (a r i : Fin n) :=
  frame (signedPlus (e i) (reference u a r i) (u i))
def helicities (a r i : Fin n) : Fin 2 := if i=a ∨ i=r then 1 else 0

theorem conjugate_wave (e : ℝ) (q u : RealNullSpinors.Spinor) :
    conjugate (signedPlus e q u)=signedMinus e q u := by funext i; simp [signedPlus,signedMinus,conjugate,minus]

theorem helicity (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ) (a r i : Fin n) :
    PhysicalPolarizationCompleteness.helicityVector (basis u e a r i) (helicities a r i)=wave u e a r i := by
  rw [basis,helicity_frame]; by_cases h : i=a
  · simp [helicities,h,wave,reference,conjugate_wave]
  · by_cases hr : i=r
    · subst i; simp [helicities,h,wave,reference,conjugate_wave]
    · simp [helicities,h,hr,wave,reference,conjugate_wave]

theorem basis_physical (p : Fin n → R4) (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ) (a r : Fin n)
    (har : a≠r) (he : ∀ i,e i=1 ∨ e i= -1) (hp : ∀ i,p i=e i • RealNullSpinors.momentumOf (u i))
    (reg : ∀ i j,i≠j → bracket (u i) (u j)≠0) : TreeInclusiveBasis.PhysicalBasis p (basis u e a r) := by
  intro i; rw [hp]; apply signed_frame _ (he i)
  by_cases h : i=a
  · subst i; simpa [reference] using reg _ _ har.symm
  · simpa [reference,h] using reg _ _ (Ne.symm h)

theorem common_plane (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ) (a r i : Fin n) (hi : i≠r) :
    Plane (u a) (wave u e a r i) := by
  by_cases ha : i=a
  · subst i; rw [wave,if_pos rfl,signedMinus,minus_eq]; apply plane_scale; apply plane_scale; exact ⟨_,rfl⟩
  · rw [wave,if_neg ha,if_neg hi,signedPlus,plus]; apply plane_scale; apply plane_scale; exact ⟨_,rfl⟩

theorem normalized_order (p : Fin n → R4) (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ)
    (a r : Fin n) (har : a≠r) (he : ∀ i,e i=1 ∨ e i= -1) (hp : ∀ i,p i=e i • RealNullSpinors.momentumOf (u i))
    (reg : ∀ i j,i≠j → bracket (u i) (u j)≠0)
    (hreg : TreeWardTheorem.InternalChannelsRegular p (Finset.univ.erase r)) (hc : ∑ i,p i=0)
    (w : List (Fin n)) (k : ℕ) (o : Order a r w k) :
    phase n*cdot (wave u e a r r) (planarCurrent p (wave u e a r) (a::w) true)=
      (Complex.I*rootTwo)^w.length*ProjectedParkeTaylor.orderedTerm u a r w := by
  have hlen := o.len
  have hw : 0<w.length := by omega
  let f := index w hw
  have hf : OrderedDiagramSets.segment f 0 (k+1)=w := hlen ▸ index_word w hw
  have hD := List.nodup_cons.mp o.unique
  have hna (i : ℕ) : f i≠a := fun hh => hD.1 (hh ▸ index_mem w hw i)
  have hnr (i : ℕ) : f i≠r := by
    have hm : f i∈(a::w).toFinset := List.mem_toFinset.mpr (List.mem_cons_of_mem _ (index_mem w hw i))
    rw [o.support] at hm; exact (Finset.mem_erase.mp hm).1
  have hr := regular p o hreg f hf
  have H := physical_order u e he a r f k (u r) (u a) (reg _ _ har.symm) (reg _ _ har)
    (fun i => reg _ _ (hna i).symm) (reg _ _ har)
    (fun i hi => reg _ _ (index_distinct w hw hD.2 i (i+1) (by omega) (by omega) (by omega)))
    (reg _ _ (hnr k)) p hp hr.1 hr.2 (conserved p hc o f hf)
  have hseq : (List.range (k+1)).map f=w := by simpa [OrderedDiagramSets.segment,List.range_eq_range'] using hf
  rw [hseq] at H
  have ha : wave u e a r a=signedMinus (e a) (u r) (u a) := by simp [wave]
  have hb : wave u e a r r=signedMinus (e r) (u a) (u r) := by simp [wave,har.symm]
  have hpos : wave u e a r ∘ f=fun i => signedPlus (e (f i)) (u a) (u (f i)) := by
    funext i; simp [Function.comp_apply,wave,hna i,hnr i]
  have hc' := congrArg Finset.card o.support
  simp only [List.toFinset_card_of_nodup o.unique,List.length_cons,hlen,Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ,Fintype.card_fin] at hc'
  have hn : n=k+3 := by omega
  rw [←hf,mixed,if_pos rfl,hpos,ha,hb,hf,hlen]
  rw [show phase n=phase (k+3) by rw [hn],←H]
  have hne := pow_ne_zero (k+1) (mul_ne_zero Complex.I_ne_zero rootTwo_ne_zero)
  field_simp

theorem dressed (p : Fin n → R4) (u : Fin n → RealNullSpinors.Spinor) (e : Fin n → ℝ)
    (a r : Fin n) (har : a≠r) (he : ∀ i,e i=1 ∨ e i= -1) (hp : ∀ i,p i=e i • RealNullSpinors.momentumOf (u i))
    (reg : ∀ i j,i≠j → bracket (u i) (u j)≠0) (hreg : TreeWardTheorem.InternalChannelsRegular p (Finset.univ.erase r))
    (hc : ∑ i,p i=0) (J : List (Fin n)) (hn : J.Nodup) (hs : J.toFinset=(Finset.univ.erase r).erase a)
    (hL : 0<J.length) (g : ℂ) (c : Fin n → ColorIndex) :
    TreeCouplingAmplitude.amplitude g p (wave u e a r) c r=DDMColorContraction.ddm g u a r J c := by
  have hua : a∈Finset.univ.erase r := Finset.mem_erase.mpr ⟨har,Finset.mem_univ _⟩
  have na : a∉J := by rw [←List.mem_toFinset,hs]; simp
  have hj := congrArg Finset.card hs
  simp only [List.toFinset_card_of_nodup hn,Finset.card_erase_of_mem hua,Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ,Fintype.card_fin] at hj
  have hl : n-2=J.length := by omega
  rw [TreeCouplingAmplitude.amplitude_scaling,color_orders (u a) p _ c a r har (common_plane u e a r) J hn hs,
    DDMColorContraction.ddm,←List.sum_map_mul_left,←List.sum_map_mul_left,hl]
  apply congrArg List.sum; apply List.map_congr_left; intro w hw
  have hperm := List.mem_permutations'.mp hw
  have hlen := hperm.length_eq
  have heq : w.toFinset=J.toFinset := by ext i; simpa using hperm.mem_iff (a:=i)
  have o : Order a r w (w.length-1) := ⟨by omega,
    List.nodup_cons.mpr ⟨fun hz => na (hperm.mem_iff.mp hz),hperm.nodup_iff.mpr hn⟩,
    by rw [List.toFinset_cons,heq,hs,Finset.insert_erase hua]⟩
  have H := normalized_order p u e a r har he hp reg hreg hc w _ o
  rw [PhysicalDDMDecomposition.normalization]
  linear_combination g^J.length*rawChain c a r w*H

end Color.PhysicalParkeTaylor
