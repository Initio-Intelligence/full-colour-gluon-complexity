import GluonHardness.CoalitionEdgeGadget

/-! Attainment for the literal beta-alpha-beta edge gadget, with explicit
boundary separation hypotheses. Global graph embedding is a separate obligation. -/
namespace CoalitionLocalGadget

theorem edge_extension {α : Type*} [DecidableEq α]
    (a b c d u v w z : α)
    (hau : a≠u) (hbv : b≠v) (huw : u≠w) (hvz : v≠z)
    (hwc : w≠c) (hzd : z≠d)
    (hl : a=b ↔ u≠v) (hr : w=z ↔ c≠d)
    (hind : ¬(a=b ∧ c=d)) :
    ∃ q : Fin 14 → α,
      q 0=a ∧ q 1=b ∧ q 2=u ∧ q 3=v ∧ q 4=w ∧ q 5=z ∧
      q 6=c ∧ q 7=d ∧ edgeScore q=16 := by
  have hm : u=v ∨ w=z := by tauto
  obtain ⟨x₁,y₁,h₁⟩ := beta_extension a b u v hau hbv hl
  obtain ⟨x₂,y₂,h₂⟩ := alpha_extension u v w z huw hvz hm
  obtain ⟨x₃,y₃,h₃⟩ := beta_extension w z c d hwc hzd hr
  refine ⟨![a,b,u,v,w,z,c,d,x₁,y₁,x₂,y₂,x₃,y₃],rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change beta ![a,b,x₁,y₁,u,v]+alpha ![u,v,x₂,y₂,w,z]+beta ![w,z,x₃,y₃,c,d]=16
  rw [h₁,h₂,h₃]
  norm_num

#print axioms edge_extension
end CoalitionLocalGadget
