import GluonHardness.GaussianRecoveryRuntime
import GluonHardness.PhysicalRankMagnitudes
import Complexity.Computability.PolyTime.Int.ExactDiv

namespace Color.BinaryScatteringPreparation
open Turing.MultiTapeTM SourceCountingReduction RationalInterpolationRuntime GaussianRecoveryRuntime
open RationalMomentumHeight RationalPolarizationFrame
set_option maxHeartbeats 1200000
abbrev Four := (Fraction×Fraction)×(Fraction×Fraction)
abbrev fourEnc := encPair (encPair fractionEncoding fractionEncoding) (encPair fractionEncoding fractionEncoding)
abbrev Momenta := List Four
abbrev momsEnc := encList fourEnc
abbrev Mask := List Bool
abbrev maskEnc := encList encBool
abbrev inputEnc := encPair momsEnc maskEnc

def rat (x : ℚ) : Fraction := (x.num,x.den)
def Rep (r : Fraction) (x : ℚ) := r.2≠0 ∧ value r=x
@[simp] theorem rep_rat (x : ℚ) : Rep (rat x) x := by
  exact ⟨by simp [rat],by simpa [rat,value] using (Rat.num_div_den x)⟩

theorem rep_zero : Rep (0,1) 0 := by norm_num [Rep,value]
theorem rep_one : Rep (1,1) 1 := by norm_num [Rep,value]

def component (p : Four) (j : ℕ) : Fraction :=
  if j=0 then p.1.1 else if j=1 then p.1.2 else if j=2 then p.2.1 else p.2.2

def zero4 : Four := (((0,1),(0,1)),((0,1),(0,1)))
def encoded {n} (p : Fin n → RationalMomentumHeight.Q4) : Momenta :=
  List.ofFn fun i => ((rat (p i 0),rat (p i 1)),(rat (p i 2),rat (p i 3)))

def mask {n} (s : Finset (Fin n)) : Mask := List.ofFn fun i => decide (i∈s)
def item (p : Momenta) (i j : ℕ) := component (p.getD i zero4) j

theorem item_encoded {n} (p : Fin n → RationalMomentumHeight.Q4) (i : Fin n) (j : Fin 4) :
    Rep (item (encoded p) i j) (p i j) := by
  fin_cases j <;> simp [item,encoded,component,List.getD_eq_getElem?_getD,i.isLt,rep_rat]

def nonzeroDen (r : Fraction) : Fraction := if r.2=0 then (0,1) else r
def invert (r : Fraction) : Fraction := if r.1=0 then (0,1) else (r.2,r.1)
def negative (r : Fraction) : Fraction := (-r.1,r.2)
def isOne (r : Fraction) := decide (r.1=r.2)

theorem Rep.safe {f x} (hf : Rep f x) : Rep (nonzeroDen f) x := by simpa [nonzeroDen,hf.1] using hf
theorem Rep.inverse {f x} (hf : Rep f x) : Rep (invert f) x⁻¹ := by
  obtain ⟨hd,rfl⟩ := hf
  by_cases hn : f.1=0
  · simp [Rep,invert,hn,value]
  · simp [Rep,invert,hn,value,inv_div]

theorem Rep.minus {a b x y} (ha : Rep a x) (hb : Rep b y) : Rep (subFraction a b) (x-y) :=
  ⟨mul_ne_zero ha.1 hb.1,by rw [subFraction_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem Rep.plus {a b x y} (ha : Rep a x) (hb : Rep b y) : Rep (addFraction a b) (x+y) :=
  ⟨mul_ne_zero ha.1 hb.1,by rw [addFraction_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem Rep.times {a b x y} (ha : Rep a x) (hb : Rep b y) : Rep (mulFraction a b) (x*y) :=
  ⟨mul_ne_zero ha.1 hb.1,by rw [mulFraction_value,ha.2,hb.2]⟩
theorem Rep.neg {f x} (hf : Rep f x) : Rep (negative f) (-x) := by
  obtain ⟨h,rfl⟩ := hf; exact ⟨h,by simp [negative,value,neg_div]⟩
theorem Rep.one_test {f x} (hf : Rep f x) : isOne f=true ↔ x=1 := by
  obtain ⟨hd,rfl⟩ := hf
  simp [isOne,value,div_eq_one_iff_eq (by exact_mod_cast hd : (f.2:ℚ)≠0)]

def coord (p : Momenta) (s : Mask) (j : ℕ) : Fraction :=
  sumFractions ((List.range p.length).map fun i => if s.getD i false then nonzeroDen (item p i j) else (0,1))

theorem coord_correct {n} (p : Fin n → RationalMomentumHeight.Q4) (s : Finset (Fin n)) (j : Fin 4) :
    Rep (coord (encoded p) (mask s) j) ((∑ i∈s,p i) j) := by
  have hm (i : Fin n) : (mask s).getD i false=decide (i∈s) := by
    simp [mask,List.getD_eq_getElem?_getD,i.isLt]
  have eq : (List.range (encoded p).length).map (fun i =>
      if (mask s).getD i false then nonzeroDen (item (encoded p) i j) else (0,1)) =
      List.ofFn (fun i : Fin n => if i∈s then nonzeroDen (item (encoded p) i j) else (0,1)) := by
    simp only [encoded,List.length_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hin : i<n := by simpa using hj
      simp [List.getElem_ofFn,mask,List.getD_eq_getElem?_getD,hin]
  rw [coord,eq]
  have el (i : Fin n) : Rep (if i∈s then nonzeroDen (item (encoded p) i j) else (0,1))
      (if i∈s then p i j else 0) := by
    split <;> first | exact (item_encoded p i j).safe | exact rep_zero
  have hd : ∀ f ∈ List.ofFn (fun i : Fin n => if i∈s then nonzeroDen (item (encoded p) i j) else (0,1)),f.2≠0 := by
    simp only [List.mem_ofFn]; rintro f ⟨i,rfl⟩; exact (el i).1
  refine ⟨GaussianInterpolationRuntime.sumFractions_den_ne_zero _ hd,?_⟩
  rw [sumFractions_correct _ hd,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,(el _).2,Finset.sum_apply]
  rw [←Finset.sum_filter]; simp

def reciprocal (p : Momenta) (s : Mask) :=
  let sq := fun j => mulFraction (coord p s j) (coord p s j)
  invert (subFraction (subFraction (subFraction (sq 0) (sq 1)) (sq 2)) (sq 3))

theorem reciprocal_correct {n} (p : Fin n → RationalMomentumHeight.Q4) (s : Finset (Fin n)) :
    Rep (reciprocal (encoded p) (mask s)) (RationalMomentumHeight.dot (∑ i∈s,p i) (∑ i∈s,p i))⁻¹ := by
  let c := coord_correct p s
  exact (((((c 0).times (c 0)).minus ((c 1).times (c 1))).minus ((c 2).times (c 2))).minus
    ((c 3).times (c 3))).inverse

end Color.BinaryScatteringPreparation
