import GluonHardness.MHVMixedChart
import GluonHardness.ProjectedParkeTaylor
import GluonHardness.PhysicalDDMDecomposition

noncomputable section
namespace Color.OrderedParkeTaylor
open FourGluonSeed (R4)
open TreeComplexAmplitude SpinorEikonal PhysicalHelicitySpinors MHVSpinorVertices MHVMomentumChart
open MHVPrefixTransport OrderedFeynmanCurrents MHVChartCurrents ProjectedColorChain
abbrev Spin := RealNullSpinors.Spinor

def links (s : ℕ → Spin) : ℕ → ℂ
  | 0 => 1
  | k+1 => links s k * bracket (s k) (s (k+1))

def posScale (q : Spin) (s : ℕ → Spin) (i : ℕ) := rootTwo/(bracket q (s i))^2

theorem factor_closed (q t : Spin) (s : ℕ → Spin) (h : bracket q t=1) (k : ℕ)
    (hz : ∀ i≤k,bracket q (s i)≠0) (ha : ∀ i<k,bracket (s i) (s (i+1))≠0) :
    MHVOrderedRecursion.factor (posScale q s) (fun i => coordinate q t (s i)) 0 k=
      rootTwo^(k+1)/(bracket q (s 0)*links s k*bracket q (s k)) := by
  induction k with
  | zero => simp [MHVOrderedRecursion.factor,posScale,links,pow_two]
  | succ k ih =>
    rw [MHVOrderedRecursion.factor,ih (fun i hi => hz i (by omega)) (fun i hi => ha i (by omega))]
    simp only [delta,Nat.zero_add,posScale,links,difference _ _ _ _ h (hz k (by omega)) (hz (k+1) le_rfl)]
    rw [pow_succ rootTwo (k+1)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,←mul_assoc]
    field_simp [hz k (by omega),hz (k+1) le_rfl,ha k (by omega)]

def chart (q t a R : Spin) (s d : ℕ → Spin) (p₀ : R4) (p : ℕ → R4)
    (ht : bracket q t=1) (h₀ : lift p₀=dyad q a)
    (hp : ∀ i,lift (p i)=dyad (s i) (d i)) (hz : ∀ i,bracket q (s i)≠0) : Data where
  q := q
  t := t
  a := a
  ref := R
  p₀ := p₀
  p := p
  v i := dotted q (s i) (d i)
  x i := coordinate q t (s i)
  e := posScale q s
  unit := ht
  seed_rep := h₀
  rep i := (hp i).trans (momentum_split _ _ _ _ ht (hz i))

def incomingWave (q s d : Spin) := (rootTwo/bracket q s) • dyad q d
def outgoingWave (s d R : Spin) := (rootTwo/bracket R d) • dyad s R

theorem plus_eq (q s d : Spin) (h : bracket q s≠0) :
    (rootTwo/(bracket q s)^2) • dyad q (dotted q s d)=incomingWave q s d := by
  rw [dotted,dyad_scale,smul_smul,incomingWave]; congr 1; field_simp

theorem root_dot (q root dr R : Spin) (h : bracket R dr≠0) :
    cdot (outgoingWave root dr R) (dyad q (-(dotted q root dr)))=
      rootTwo/2*(bracket q root)^2 := by
  have hn : -(dotted q root dr)=(-bracket q root) • dr := by simp [dotted]
  rw [hn,dyad_scale,outgoingWave,PhysicalSeparatedVertices.dot_scale,dot_dyad,alt root q]
  field_simp

theorem root_phase (k : ℕ) : PhysicalDDMChains.phase (k+3)/(Complex.I*rootTwo)^(k+1)*
      (-(rootTwo^(k+1)))= -Complex.I := by
  simp only [PhysicalDDMChains.phase,Nat.add_sub_cancel,mul_pow,pow_succ Complex.I]
  have hi := pow_ne_zero k Complex.I_ne_zero
  have hr := pow_ne_zero (k+1) rootTwo_ne_zero
  field_simp
  simp [Complex.I_sq]

theorem links_ne (s : ℕ → Spin) (k : ℕ) (ha : ∀ i<k,bracket (s i) (s (i+1))≠0) :
    links s k≠0 := by
  induction k with
  | zero => simp [links]
  | succ k ih => exact mul_ne_zero (ih (fun i hi => ha i (by omega))) (ha k (by omega))

/-- The amputated, root-contracted ordered Feynman recursion, including its
DDM phase and generator normalization, at arbitrary multiplicity. -/
theorem normalized (q t a R root dr Rr : Spin) (s d : ℕ → Spin) (p₀ : R4) (p : ℕ → R4)
    (ht : bracket q t=1) (h₀ : lift p₀=dyad q a)
    (hp : ∀ i,lift (p i)=dyad (s i) (d i)) (hz : ∀ i,bracket q (s i)≠0)
    (hR : bracket R a=rootTwo) (hr : bracket q root≠0) (hRr : bracket Rr dr≠0)
    (k : ℕ) (ha : ∀ i<k,bracket (s i) (s (i+1))≠0) (hlast : bracket (s k) root≠0)
    (hpos : ∀ b j,0<j → b+j≤k → massSq (momentum p b (j+1))≠0)
    (hmix : ∀ i<k,massSq (p₀+momentum p 0 (i+1))≠0)
    (hc : dyad q a+(∑ i∈Finset.range (k+1),dyad (s i) (d i))= -dyad root dr) :
    PhysicalDDMChains.phase (k+3)/(Complex.I*rootTwo)^(k+1)*
      cdot (outgoingWave root dr Rr) (mixedSource p (fun i => incomingWave q (s i) (d i)) p₀ (dyad q R) k)=
      -Complex.I*(bracket q root)^3/(bracket q (s 0)*links s k*bracket (s k) root) := by
  let D := chart q t a R s d p₀ p ht h₀ hp hz
  have hw : wave D=fun i => incomingWave q (s i) (d i) := funext (fun i => plus_eq _ _ _ (hz i))
  have H := shell_data q t a root dr s d ht (k+1) (fun i _ => hz i) hr hc
  dsimp only at H
  have hdelta (i : ℕ) (hi : i<k) : delta D.x i≠0 := by
    change coordinate q t (s i)-coordinate q t (s (i+1))≠0
    rw [difference _ _ _ _ ht (hz _) (hz _)]; exact div_ne_zero (ha _ hi) (mul_ne_zero (hz _) (hz _))
  have hlast' := difference q t root (s k) ht hr (hz k)
  rw [alt root (s k)] at hlast'
  have hn : coordinate q t root≠D.x k := sub_ne_zero.mp
    (hlast'.symm ▸ div_ne_zero (neg_ne_zero.mpr hlast) (mul_ne_zero hr (hz k)))
  have Hs := MHVMixedChart.on_shell D k hdelta hpos
    (fun i hi => (mixed_square D i) ▸ hmix i hi) (coordinate q t root) H.2 hn
  rw [←hw]
  change _ * cdot _ (mixedSource D.p (wave D) D.p₀ (MHVMixedChart.seedWave D) k)=_
  rw [Hs]
  have hv : vector D 0 (k+1)=dyad q (-(dotted q root dr)) := by
    change dyad q (MHVOrderedRecursion.block _ 0 _)=_
    simpa only [MHVOrderedRecursion.block,Nat.zero_add,D,chart] using congrArg (dyad q) H.1
  rw [hv]
  have hscale (B C : C4) (z : ℂ) : cdot B (z • C)=z*cdot B C := by
    simpa only [one_smul,one_mul] using PhysicalSeparatedVertices.dot_scale 1 z B C
  rw [hscale,root_dot _ _ _ _ hRr]
  change _ * ((bracket R a/(coordinate q t root-coordinate q t (s k))*
    MHVOrderedRecursion.factor (posScale q s) (fun i => coordinate q t (s i)) 0 k)*_)=_
  rw [hR,hlast',factor_closed _ _ _ ht k (fun i _ => hz i) ha]
  calc
    _ = (PhysicalDDMChains.phase (k+3)/(Complex.I*rootTwo)^(k+1)*(-(rootTwo^(k+1))))*
        (bracket q root)^3/(bracket q (s 0)*links s k*bracket (s k) root) := by
      have h₂ := rootTwo_sq
      field_simp [hr,hz k,hz 0,hlast,links_ne s k ha,rootTwo_ne_zero,Complex.I_ne_zero]
      ring_nf at h₂ ⊢
      rw [h₂] <;> ring
    _ = _ := by rw [root_phase]

end Color.OrderedParkeTaylor
