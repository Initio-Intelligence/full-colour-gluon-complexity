import GluonHardness.CountingGlobalRibbonCuts

/-! Exact dart numbering for the executed global graph: wheel edges, chain
edges, then incidence-indexed strips, retaining every parallel edge. -/
namespace CountingGlobalRibbonEnumeration
open CountingGlobalRibbonCuts Color.MedialNetwork
set_option backward.isDefEq.respectTransparency false

abbrev Edge := CountingGlobalGraphCore.Edge

def raw (N M r : Nat) : D N M r ≃ Edge N M r × Fin 2 where
  toFun := Sum.elim (fun x=>(.inl (x.1,x.2.1),x.2.2))
    (fun x=>Sum.elim (Sum.elim (fun d=>(.inr (.inl (x.1,d.1)),d.2))
      (fun d=>let a:=CountingColorMixerStripGraph.dartEnumeration (2*r-1) d
        (.inr (.inr ((x.1,0),a.1)),a.2)))
      (fun d=>let a:=CountingColorMixerStripGraph.dartEnumeration (2*r-1) d
        (.inr (.inr ((x.1,1),a.1)),a.2)) x.2)
  invFun := fun x=>Sum.elim (fun vi=>.inl (vi.1,(vi.2,x.2)))
    (Sum.elim (fun ei=>.inr (ei.1,.inl (.inl (ei.2,x.2))))
      (fun di=>.inr (di.1.1,if di.1.2=0 then .inl (.inr
        ((CountingColorMixerStripGraph.dartEnumeration (2*r-1)).symm (di.2,x.2)))
        else .inr ((CountingColorMixerStripGraph.dartEnumeration (2*r-1)).symm (di.2,x.2))))) x.1
  left_inv := by
    rintro (⟨v,e,s⟩|⟨e,(d|d)|d⟩)
    · rfl
    · rfl
    · simp
    · simp
  right_inv := by
    rintro ⟨(⟨v,i⟩|⟨e,i⟩|⟨⟨e,s⟩,i⟩),t⟩
    · rfl
    · rfl
    · fin_cases s <;> simp

def dartEnumeration (N M r : Nat) : D N M r ≃ Dart (CountingGlobalGraphCore.edgeCount N M r) :=
  (raw N M r).trans (Equiv.prodCongr (CountingGlobalGraphCore.edgeEnumeration N M r) (Equiv.refl _))

@[simp] theorem wheel (N M r : Nat) (v : Fin N) (d : Dart 55) :
    dartEnumeration N M r (.inl (v,d))=(CountingGlobalGraphCore.edgeEnumeration N M r (.inl (v,d.1)),d.2) := rfl
@[simp] theorem chain (N M r : Nat) (e : Fin M) (d : Dart 37) :
    dartEnumeration N M r (.inr (e,.inl (.inl d)))=
      (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inl (e,d.1))),d.2) := rfl
@[simp] theorem leftStrip (N M r : Nat) (e : Fin M) (d : CountingColorMixerStrip.RawDart (2*r-1)) :
    dartEnumeration N M r (.inr (e,.inl (.inr d)))=
      (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inr ((e,0),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).1))),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).2) := rfl
@[simp] theorem rightStrip (N M r : Nat) (e : Fin M) (d : CountingColorMixerStrip.RawDart (2*r-1)) :
    dartEnumeration N M r (.inr (e,.inr d))=
      (CountingGlobalGraphCore.edgeEnumeration N M r (.inr (.inr ((e,1),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).1))),
        (CountingColorMixerStripGraph.dartEnumeration (2*r-1) d).2) := rfl

#print axioms dartEnumeration
end CountingGlobalRibbonEnumeration
