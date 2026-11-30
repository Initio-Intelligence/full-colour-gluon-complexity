import GluonHardness.EncodedSeedCoordinates

/-! The actual bounded scans return enough legal nodes for both interpolation stages. -/
namespace EncodedLegalNodes
open EncodedParentCoordinates EncodedParentHierarchy EncodedSeedCoordinates Color

 theorem filter_length_ge (test : ℕ → Bool) (bound count : ℕ) (nodes : Fin count → ℕ)
    (hi : Function.Injective nodes) (hb : ∀ i,nodes i<bound) (ht : ∀ i,test (nodes i)=true) :
    count≤((List.range bound).filter test).length := by
  classical
  let f : Fin count → {x // x∈((List.range bound).filter test).toFinset} := fun i =>
    ⟨nodes i, by simp [hb i,ht i]⟩
  have hf : Function.Injective f := by
    intro a b h
    exact hi (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective f hf
  have hn : ((List.range bound).filter test).Nodup := (List.nodup_range).filter _
  simpa only [Fintype.card_fin,Fintype.card_coe,List.toFinset_card_of_nodup hn] using hcard

 theorem outerNodes_length (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) :
    (outerNodes (parentList parentZ n) (parentList parentW n) n).length=outerCount n := by
  obtain ⟨nodes,hi,hl,hn⟩ := CurrentInterpolation.exists_bounded_legal_nodes
    SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW n
  choose js hj hcast using hn
  let ns : Fin (outerCount n) → ℕ := fun i => js i+1
  have hni : Function.Injective ns := by
    intro a b hab
    apply hi
    rw [hcast a,hcast b]
    exact congrArg (fun t : ℕ => (t : ℂ)) hab
  have hnb : ∀ i,ns i<2*outerCount n+1 := by
    intro i
    have hh := hj i
    change js i+1<2*outerCount n+1
    change js i<2*(outerCount n-1)+1 at hh
    have hc : 1≤outerCount n := by unfold outerCount; omega
    omega
  have hnt : ∀ i,outerLegal (parentList parentZ n) (parentList parentW n) n (ns i : ℤ)=true := by
    intro i
    apply (outerLegal_correct parentZ parentW n (ns i)).mpr
    have hh := hl i
    rw [hcast i] at hh
    simpa only [Int.cast_natCast,ns] using hh
  have hlen := filter_length_ge (fun j : ℕ => outerLegal (parentList parentZ n) (parentList parentW n) n (j : ℤ)) _ _ ns hni hnb hnt
  simp only [outerNodes,List.length_take,Nat.min_eq_left hlen]

 theorem outerNodes_legal (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n x : ℕ)
    (hx : x∈outerNodes (parentList parentZ n) (parentList parentW n) n) :
    x≤2*outerCount n ∧ MetricCurrentEvolution.Legal SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW n (x : ℂ) := by
  have hh := List.mem_filter.mp (List.mem_of_mem_take hx)
  refine ⟨by have := List.mem_range.mp hh.1; omega,?_⟩
  simpa only [Int.cast_natCast] using (outerLegal_correct parentZ parentW n (x : ℤ)).mp hh.2

 theorem outerNodes_nodup (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) :
    (outerNodes (parentList parentZ n) (parentList parentW n) n).Nodup := by
  apply List.Pairwise.take
  exact (List.nodup_range).filter _

 theorem innerNodes_length (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (x : ℤ)
    (hx : MetricCurrentEvolution.Legal SeedAngularCurrent.hardZ SeedAngularCurrent.hardW
      parentZ parentW n (x : ℂ)) :
    (innerNodes (parentList parentZ n) (parentList parentW n) n x).length=innerCount n := by
  obtain ⟨nodes,hi,hl,hn,_⟩ := RealSliceCurrent.seed_real_slice_recovery parentZ parentW (x : ℂ) n hx
  choose js hj hcast using hn
  have hni : Function.Injective js := by
    intro a b hab
    apply hi
    rw [hcast a,hcast b,hab]
  have hnb : ∀ i,js i<2*innerCount n+1 := by
    intro i
    have hh := hj i
    change js i≤2*innerCount n at hh
    omega
  have hnt : ∀ i,innerLegal (parentList parentZ n) (parentList parentW n) n x (js i : ℤ)=true := by
    intro i
    apply (innerLegal_correct parentZ parentW n x (js i)).mpr
    have hh := hl i
    rw [hcast i] at hh
    simpa only [Int.cast_natCast] using hh
  have hlen := filter_length_ge (fun j : ℕ => innerLegal (parentList parentZ n) (parentList parentW n) n x (j : ℤ)) _ _ js hni hnb hnt
  change innerCount n≤_ at hlen
  simp only [innerNodes,List.length_take,Nat.min_eq_left hlen]

 theorem innerNodes_legal (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (x : ℤ) (s : ℕ)
    (hs : s∈innerNodes (parentList parentZ n) (parentList parentW n) n x) :
    s≤2*innerCount n ∧ PolynomialCurrentPath.Legal
      (RealSliceCurrent.Zpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW (x : ℂ))
      (RealSliceCurrent.Wpath SeedAngularCurrent.hardZ SeedAngularCurrent.hardW parentZ parentW (x : ℂ))
      n (s : ℂ) := by
  have hh := List.mem_filter.mp (List.mem_of_mem_take hs)
  refine ⟨by have := List.mem_range.mp hh.1; omega,?_⟩
  simpa only [Int.cast_natCast] using (innerLegal_correct parentZ parentW n x (s : ℤ)).mp hh.2

 theorem innerNodes_nodup (parentZ parentW : ∀ k,Fin 4 ⊕ Fin k) (n : ℕ) (x : ℤ) :
    (innerNodes (parentList parentZ n) (parentList parentW n) n x).Nodup := by
  apply List.Pairwise.take
  exact (List.nodup_range).filter _

#print axioms outerNodes_length
#print axioms outerNodes_legal
#print axioms innerNodes_length
#print axioms innerNodes_legal
end EncodedLegalNodes
