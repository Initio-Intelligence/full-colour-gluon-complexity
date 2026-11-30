import GluonHardness.MultiSoftPrefixBoundary
import GluonHardness.TreeInitialEmbedding

/-! The initial retained prefix is exactly the explicit four-gluon Feynman seed. -/
noncomputable section
namespace Color.MultiSoftPrefixSeed
open FourGluonSeed MultiSoftRecoil MultiSoftPrefixes MultiSoftPrefixBoundary
variable {m : ℕ}

theorem support_zero : support m 0=Finset.univ.map (TreeInitialEmbedding.initialEmbedding 4 m) := by
  ext i
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and,Nat.add_zero,Finset.mem_map]
  constructor
  · intro hi
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩
    exact j.isLt

theorem prefix_seed_momentum (q : Fin m → R4) :
    MultiSoftPrefixes.momenta q 0 (0 : Fin 0 → ℝ) ∘ Fin.castAdd m=momentum := by
  funext i
  simp only [Function.comp_apply,MultiSoftPrefixes.momenta,embed_zero,
    TreeJointChannelBridge.actualMomenta,ratioEnergy_zero]
  exact RealDirectionGeneric.full_zero_hard m q i

theorem seed_polarizations (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (i : Fin 4) (a : Fin 2) :
    fullPolarizations q E 0 (Fin.castAdd m i) a=polarization i a := by
  change MultiSoftRecoil.polarizations q E 0 (finSumFinEquiv.symm (Fin.castAdd m i)) a=polarization i a
  have hi : Fin.castAdd m i=finSumFinEquiv (Sum.inl i) := rfl
  rw [hi,Equiv.symm_apply_apply]
  simp only [MultiSoftRecoil.polarizations]
  split_ifs with h
  · subst i
    have hb : totalOutgoing q 0=base := by simp [totalOutgoing]
    rw [hb,base_incoming.2]
    have ht : dot (-momentum 1) (polarization 1 a)=0 := by
      have hh := polarization_transverse 1 a
      simp only [dot,Pi.neg_apply] at hh ⊢
      linear_combination -hh
    simp only [transported,ht,zero_div,zero_smul,sub_zero]
  · rfl

theorem prefix_seed_amplitude (q : Fin m → R4) (E : Fin m → Fin 2 → R4)
    (a : Fin (4+m) → Fin 2) (c : Fin (4+m) → ColorIndex) :
    prefixAmplitude q E a c 0 (0 : Fin 0 → ℝ)=
      feynmanAmplitude (fun i : Fin 4 => polarization i (a (Fin.castAdd m i))) (c ∘ Fin.castAdd m) := by
  unfold prefixAmplitude
  rw [support_zero]
  have hz : (0 : Fin (4+m))=Fin.castAdd m (0 : Fin 4) := rfl
  rw [hz,TreeInitialEmbedding.supported_seed_amplitude m _ _ c (prefix_seed_momentum q)]
  congr 1
  funext i
  simp only [Function.comp_apply,MultiSoftPrefixes.polarizations,embed_zero,ratioEnergy_zero]
  exact seed_polarizations q E i _

#print axioms prefix_seed_momentum
#print axioms seed_polarizations
#print axioms prefix_seed_amplitude
end Color.MultiSoftPrefixSeed
