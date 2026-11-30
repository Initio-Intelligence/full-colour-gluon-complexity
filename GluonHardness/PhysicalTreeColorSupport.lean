import GluonHardness.PhysicalTreeColorExpansion

namespace Color.PhysicalTreeColorSupport
open FourGluonSeed TreeComplexAmplitude PhysicalColorWordExpansion PhysicalTreeColorExpansion

theorem in_scaled {α} (a : ℝ) {xs : List (Entry α)} {z} (h : z∈scaled a xs) :
    ∃ x∈xs,z.1=x.1 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact ⟨x,hx,rfl⟩

theorem pair_perm {α} {xs ys : List (Entry α)} {l r : List α} (p q : R4)
    (hx : ∀ x∈xs,(labels x.1).Perm l) (hy : ∀ y∈ys,(labels y.1).Perm r) :
    ∀ z∈pairList p q xs ys,(labels z.1).Perm (l++r) := by
  intro z hz; obtain ⟨x,hx',hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hz
  exact (hx x hx').append (hy y hy')

theorem triple_perm {α} {xs ys zs : List (Entry α)} {l r k : List α}
    (hx : ∀ x∈xs,(labels x.1).Perm l) (hy : ∀ y∈ys,(labels y.1).Perm r) (hz : ∀ z∈zs,(labels z.1).Perm k) :
    ∀ w∈tripleList xs ys zs,(labels w.1).Perm (l++r++k) := by
  intro w hw; obtain ⟨x,h₁,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨y,h₂,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨z,h₃,hw⟩ := List.mem_flatMap.mp hw
  have a := hx x h₁; have b := hy y h₂; have d := hz z h₃
  simp only [threeEntries,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · simpa only [labels,List.append_assoc] using a.append (b.append d)
  · have hp := (b.append (a.append d)).trans (show (r++(l++k)).Perm (l++r++k) by
      rw [←List.append_assoc]; exact List.perm_append_comm.append_right k)
    exact hp
  · exact (d.append (a.append b)).trans List.perm_append_comm

theorem all_terms {n : ℕ} (p : Fin n → R4) (ε : Fin n → C4) (t : TreeAmplitudeModel.Tree n) (amp : Bool) :
    ∀ x∈terms p ε t amp,(labels x.1).Perm t.leaves := by
  induction t generalizing amp with
  | leaf i =>
    intro z hz; simp only [terms,List.mem_singleton] at hz; subst z; rfl
  | cubic t u ht hu =>
    have hh := pair_perm (t.momentum p) (u.momentum p) (ht false) (hu false)
    cases amp
    · intro z hz; obtain ⟨x,hx,he⟩ := in_scaled _ hz; rw [he]; exact hh x hx
    · exact hh
  | quartic t u v ht hu hv =>
    have hh := triple_perm (ht false) (hu false) (hv false)
    cases amp
    · intro z hz; obtain ⟨x,hx,he⟩ := in_scaled _ hz; rw [he]; exact hh x hx
    · exact hh

end Color.PhysicalTreeColorSupport
