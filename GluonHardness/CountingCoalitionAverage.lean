import GluonHardness.CountingCoalitionTransfer

/-! Exact averaged alpha/beta-chain kernel for the fixed 64-color application.
The separate chain-fiber equivalence must connect this kernel to graph colors. -/
noncomputable section
namespace CountingCoalitionAverage
open CountingCoalitionLocal CountingCoalitionTransfer
open scoped BigOperators
set_option maxHeartbeats 800000

def chainApply {q : Nat} (f : Vector q) : Vector q := betaApply (alphaApply (betaApply f))

def edgeKernel {q : Nat} (l r : Pair q) : Rat :=
  ∑u : Pair q, ∑v : Pair q,
    (betaCount q l.1 l.2 u.1 u.2 : Rat) * (alphaCount q u.1 u.2 v.1 v.2 : Rat) *
      (betaCount q v.1 v.2 r.1 r.2 : Rat)

theorem chain_apply_sum {q : Nat} (f : Vector q) (l : Pair q) :
    chainApply f l = ∑r : Pair q, edgeKernel l r * f r := by
  unfold chainApply betaApply alphaApply edgeKernel
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑u : Pair q, ∑r : Pair q, ∑v : Pair q,
        (betaCount q l.1 l.2 u.1 u.2 : Rat) *
          ((alphaCount q u.1 u.2 v.1 v.2 : Rat) * ((betaCount q v.1 v.2 r.1 r.2 : Rat)*f r)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

theorem chain_byType {q : Nat} (s t : Rat) :
    chainApply (q := q) (byType s t) = byType
      (((q : Rat)-1)^2*((q : Rat)-2)^3*t)
      (((q : Rat)-1)*((q : Rat)-2)^3*s +
        (q : Rat)*((q : Rat)-1)^2*((q : Rat)-2)^2*t) := by
  unfold chainApply
  rw [beta_byType,alpha_byType,beta_byType]
  congr 1 <;> ring

theorem sum_same {q : Nat} (f : Vector q) :
    (∑r : Pair q,f r*byType 1 0 r) = CountingColorMixerTransfer.totalS f := by
  simp [byType,Fintype.sum_prod_type,CountingColorMixerTransfer.totalS,mul_ite]

theorem sum_distinct {q : Nat} (f : Vector q) :
    (∑r : Pair q,f r*byType 0 1 r) = CountingColorMixerTransfer.totalD f := by
  simp only [byType,Fintype.sum_prod_type,mul_ite,mul_zero,mul_one,
    CountingColorMixerTransfer.totalD,CountingColorMixerTransfer.column]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b=a <;> simp [h]

theorem right_project_64 (l r : Pair 64) :
    CountingColorMixerTransfer.project (edgeKernel l) r =
      if l.1=l.2 then (if r.1=r.2 then 0 else (1876833 : Rat)/8)
      else if r.1=r.2 then (1876833 : Rat)/8 else 242172 := by
  have hs : CountingColorMixerTransfer.totalS (edgeKernel l)=
      byType (q := 64) 0 15014664 l := by
    rw [← sum_same,← chain_apply_sum,chain_byType]
    norm_num
  have hd : CountingColorMixerTransfer.totalD (edgeKernel l)=
      byType (q := 64) 945923832 976437504 l := by
    rw [← sum_distinct,← chain_apply_sum,chain_byType]
    norm_num
  rcases r with ⟨a,b⟩
  by_cases hr : a=b
  · subst b
    rw [CountingColorMixerTransfer.project_same (by decide),hs]
    by_cases hl : l.1=l.2 <;> norm_num [byType,hl]
  · rw [CountingColorMixerTransfer.project_distinct _ _ hr,hd]
    by_cases hl : l.1=l.2 <;> norm_num [byType,hl,hr]

theorem project_byType_64 (s t : Rat) (p : Pair 64) :
    CountingColorMixerTransfer.project (byType s t) p = byType s t p := by
  have hs : CountingColorMixerTransfer.totalS (byType (q := 64) s t)=64*s := by
    simp [CountingColorMixerTransfer.totalS,byType]
  have hd : CountingColorMixerTransfer.totalD (byType (q := 64) s t)=4032*t := by
    unfold CountingColorMixerTransfer.totalD CountingColorMixerTransfer.column
    have he (a z : Fin 64) : (if z≠a then byType s t (z,a) else 0) =
        if z≠a then t else 0 := by by_cases h : z=a <;> simp [h,byType]
    simp_rw [he,sum_ne_const]
    norm_num
    ring
  rcases p with ⟨a,b⟩
  by_cases h : a=b
  · subst b
    rw [CountingColorMixerTransfer.project_same (by decide),hs]
    simp [byType]
  · rw [CountingColorMixerTransfer.project_distinct _ _ h,hd]
    simp [byType,h]
    ring

def logicalKernel (s t : Bool) : Rat :=
  if s then (if t then 0 else 1876833/8) else if t then 1876833/8 else 242172

theorem both_project_64 (l r : Pair 64) :
    CountingColorMixerTransfer.project
      (fun p => CountingColorMixerTransfer.project (edgeKernel p) r) l =
      logicalKernel (decide (l.1=l.2)) (decide (r.1=r.2)) := by
  have he : (fun p => CountingColorMixerTransfer.project (edgeKernel p) r) =
      byType (q := 64) (if r.1=r.2 then 0 else 1876833/8)
        (if r.1=r.2 then 1876833/8 else 242172) := by
    funext p
    exact right_project_64 p r
  rw [he,project_byType_64]
  simp [logicalKernel,byType]

theorem logicalKernel_pos {s t : Bool} (h : ¬(s=true ∧ t=true)) : 0<logicalKernel s t := by
  cases s <;> cases t <;> norm_num [logicalKernel] at *

#print axioms chain_apply_sum
#print axioms chain_byType
#print axioms both_project_64
#print axioms logicalKernel_pos
end CountingCoalitionAverage
