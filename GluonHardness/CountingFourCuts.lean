import GluonHardness.PermutationFirstReturnQuotients
import GluonHardness.PermutationPairTransport

/-! Four distinct points on one cycle, with two prescribed adjacent pairs,
have the unique alternating-pair first-return order. -/
noncomputable section
namespace CountingFourCuts
open Equiv.Perm PermutationFirstReturn CoalitionRibbonSplice
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def cycle : Equiv.Perm (Fin 4) where
  toFun := ![1,2,3,0]
  invFun := ![3,0,1,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem classify : ∀σ : Equiv.Perm (Fin 4),σ 0=1 → σ 2=3 → σ.SameCycle 0 2 → σ=cycle := by
  decide +kernel

variable {D : Type*} [Fintype D] [DecidableEq D]

def cuts (mark : Fin 4 → D) : Finset D := Finset.univ.image mark

def enumeration (mark : Fin 4 → D) (hm : Function.Injective mark) : Fin 4 ≃ cuts mark :=
  Equiv.ofBijective (fun i=>⟨mark i,by simp [cuts]⟩) ⟨by
    intro i j h
    exact hm (congrArg Subtype.val h),by
    rintro ⟨d,hd⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨i,rfl⟩⟩

@[simp] theorem enumeration_val (mark : Fin 4 → D) (hm : Function.Injective mark) (i : Fin 4) :
    (enumeration mark hm i).val=mark i := rfl

def numbered (f : Equiv.Perm D) (mark : Fin 4 → D) (hm : Function.Injective mark) : Equiv.Perm (Fin 4) :=
  ((enumeration mark hm).trans (restrict f (cuts mark))).trans (enumeration mark hm).symm

theorem numbered_step (f : Equiv.Perm D) (mark : Fin 4 → D) (hm : Function.Injective mark)
    (i j : Fin 4) (h : f (mark i)=mark j) : numbered f mark hm i=j := by
  have he : restrict f (cuts mark) (enumeration mark hm i)=enumeration mark hm j := by
    apply restrict_eq_of_path _ _ _ _ 1 (by omega)
    · simpa only [pow_one,enumeration_val] using h
    · intro k hk hkn; omega
  simp only [numbered,Equiv.trans_apply,he,Equiv.symm_apply_apply]

theorem numbered_cycle (f : Equiv.Perm D) (mark : Fin 4 → D) (hm : Function.Injective mark)
    (h01 : f (mark 0)=mark 1) (h23 : f (mark 2)=mark 3) (h02 : f.SameCycle (mark 0) (mark 2)) :
    numbered f mark hm=cycle := by
  apply classify _ (numbered_step f mark hm 0 1 h01) (numbered_step f mark hm 2 3 h23)
  have hh := (PermutationFirstReturn.sameCycle_iff f (cuts mark)
    (enumeration mark hm 0) (enumeration mark hm 2)).mpr h02
  simpa only [Equiv.symm_apply_apply] using
    (sameCycle_transport (enumeration mark hm).symm (restrict f (cuts mark)) (numbered f mark hm)
      (fun _=>by simp [numbered]) _ _).mp hh

#print axioms classify
#print axioms numbered_cycle
end CountingFourCuts
