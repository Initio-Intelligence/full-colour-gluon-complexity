import GluonHardness.OrderedParkeTaylor
noncomputable section
namespace Color.RealOrderedParkeTaylor
open FourGluonSeed (R4)
open SpinorEikonal TreeComplexAmplitude PhysicalHelicitySpinors MHVSpinorVertices MHVPrefixTransport
open ProjectedColorChain OrderedParkeTaylor OrderedFeynmanCurrents
open scoped ComplexConjugate
variable {ι : Type*}

theorem path_snoc (u : ι → Spin) (a r z : ι) (L : List ι) :
    path u a r (L++[z])=path u a z L*(bracket (u z) (u r))⁻¹ := by
  induction L generalizing a with
  | nil => rfl
  | cons j L ih => simp [path,ih,mul_assoc]

theorem path_links (u : ι → Spin) (a r : ι) (f : ℕ → ι) (k : ℕ) :
    path u a r ((List.range (k+1)).map f)=
      (bracket (u a) (u (f 0))*links (u ∘ f) k*bracket (u (f k)) (u r))⁻¹ := by
  induction k generalizing r with
  | zero => simp [links,path,mul_comm]
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,path_snoc,ih,links]
    simp only [Function.comp_apply,mul_inv_rev]; ring

def signedD (e : ℝ) (u : Spin) := (e:ℂ) • bar u
def signedPlus (e : ℝ) (q u : Spin) := (e:ℂ) • plus q u
def signedMinus (e : ℝ) (q u : Spin) := (e:ℂ) • minus q u

theorem momentum_eq (e : ℝ) (u : Spin) : lift (e • RealNullSpinors.momentumOf u)=dyad u (signedD e u) := by
  rw [signedD,dyad_scale,←real_momentum]; funext i; simp [lift]
theorem plus_wave (e : ℝ) (q u : Spin) : incomingWave q u (signedD e u)=signedPlus e q u := by
  simp only [incomingWave,signedD,dyad_scale,smul_smul,signedPlus,plus,mul_comm]
theorem minus_wave (e : ℝ) (he : e=1 ∨ e= -1) (q u : Spin) :
    outgoingWave u (signedD e u) (bar q)=signedMinus e q u := by
  rw [outgoingWave,signedD,scale_right,signedMinus,minus_eq,smul_smul]
  rcases he with rfl|rfl <;> simp [div_neg,neg_smul]

theorem signed_frame (e : ℝ) (he : e=1 ∨ e= -1) (q u : Spin) (h : bracket q u≠0) :
    let p := e • RealNullSpinors.momentumOf u
    let B := signedPlus e q u
    (∀ a,FourGluonSeed.dot p (frame B a)=0) ∧
      (∀ a b,FourGluonSeed.dot (frame B a) (frame B b)= -(if a=b then 1 else 0)) := by
  have hn := plus_null q u
  have ht := transverse e q u
  have hu := plus_unit q u h
  apply physical_frame
  · rw [signedPlus]; simpa only [one_smul,one_mul,ht,mul_zero] using PhysicalSeparatedVertices.dot_scale 1 (e:ℂ) (lift (e • RealNullSpinors.momentumOf u)) (plus q u)
  · rw [signedPlus,PhysicalSeparatedVertices.dot_scale,hn,mul_zero]
  · have hc : conjugate (signedPlus e q u)=(e:ℂ) • minus q u := by
      funext i; simp [signedPlus,conjugate,minus]
    rw [hc,signedPlus,PhysicalSeparatedVertices.dot_scale,hu]
    rcases he with rfl|rfl <;> simp [div_neg,neg_smul]

/-- On real signed null momenta these explicitly normalized helicities in a
physical transverse frame give the repository's ordered Parke–Taylor term. -/
theorem physical_order (u : ι → Spin) (e : ι → ℝ) (he : ∀ i,e i=1 ∨ e i= -1)
    (a r : ι) (f : ℕ → ι) (k : ℕ) (refA refR : Spin)
    (ha : bracket refA (u a)≠0) (hr : bracket refR (u r)≠0)
    (hz : ∀ i,bracket (u a) (u (f i))≠0) (har : bracket (u a) (u r)≠0)
    (hnext : ∀ i<k,bracket (u (f i)) (u (f (i+1)))≠0) (hl : bracket (u (f k)) (u r)≠0)
    (p : ι → R4) (hp : ∀ j,p j=e j • RealNullSpinors.momentumOf (u j))
    (hpos : ∀ b j,0<j → b+j≤k → massSq (momentum (p ∘ f) b (j+1))≠0)
    (hmix : ∀ j<k,massSq (p a+momentum (p ∘ f) 0 (j+1))≠0)
    (hc : p a+momentum (p ∘ f) 0 (k+1)= -p r) :
    PhysicalDDMChains.phase (k+3)/(Complex.I*rootTwo)^(k+1)*
      cdot (signedMinus (e r) refR (u r))
        (mixedSource (p ∘ f) (fun i => signedPlus (e (f i)) (u a) (u (f i)))
          (p a) (signedMinus (e a) refA (u a)) k)=
      ProjectedParkeTaylor.orderedTerm u a r ((List.range (k+1)).map f) := by
  let d := fun j => signedD (e j) (u j)
  have hrep (j : ι) : lift (p j)=dyad (u j) (d j) := by rw [hp]; exact momentum_eq _ _
  have hb (v : Spin) (j : ι) (h : bracket v (u j)≠0) : bracket (bar v) (d j)≠0 := by
    change bracket _ ((e j:ℂ) • _ )≠0
    rw [scale_right,←conj_bracket]
    apply mul_ne_zero _ (by simpa using h); rcases he j with h'|h' <;> simp [h']
  let t := (bracket (u a) (u r))⁻¹ • u r
  have ht : bracket (u a) t=1 := by rw [show t=_ from rfl,scale_right,inv_mul_cancel₀ har]
  let R := (rootTwo/bracket (bar refA) (d a)) • bar refA
  have hR : bracket R (d a)=rootTwo := by change bracket (_ • _) _=_; rw [scale_left]; field_simp [hb _ _ ha]
  have hseed : dyad (u a) R=signedMinus (e a) refA (u a) := by
    change dyad _ (_ • _)=_; rw [dyad_scale]; exact minus_wave _ (he a) _ _
  have hc' := congrArg lift hc
  rw [lift_add,lift_neg,hrep,hrep] at hc'
  have hm : lift (momentum (p ∘ f) 0 (k+1))=∑ i∈Finset.range (k+1),dyad (u (f i)) (d (f i)) := by
    simp_rw [←hrep]; funext j; simp [momentum,lift,Finset.sum_apply]
  rw [hm] at hc'
  have H := normalized (u a) t (d a) R (u r) (d r) (bar refR) (u ∘ f) (d ∘ f) (p a) (p ∘ f)
    ht (hrep a) (fun i => hrep _) hz hR har (hb _ _ hr) k hnext hl hpos hmix hc'
  simp only [Function.comp_apply] at H
  rw [hseed] at H
  simp only [d,minus_wave _ (he r),plus_wave] at H
  unfold ProjectedParkeTaylor.orderedTerm
  rw [path_links,ProjectedParkeTaylor.angle,ProjectedParkeTaylor.angle,alt (u r) (u a)]
  rw [H]
  field_simp [har] <;> ring

end Color.RealOrderedParkeTaylor
