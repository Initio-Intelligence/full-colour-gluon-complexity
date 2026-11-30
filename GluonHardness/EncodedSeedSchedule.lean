import GluonHardness.EncodedParentCoordinates

/-! Executable finite growth/mixing/word schedules, shared across Lean environments. -/
namespace EncodedSeedSchedule

def passPairs (r : ℕ) : List (ℕ × ℕ) := (List.range r).reverse.map (fun i => (i,i))

def mixingPairs (r k : ℕ) : List (ℕ × ℕ) := (List.range k).flatMap (fun _ => passPairs r)

def schedulePairs (growth mix : ℕ) (word : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.replicate growth (0,0) ++ mixingPairs (4+growth) mix ++ word

def parentZ (growth mix : ℕ) (word : List (ℕ × ℕ)) : List ℕ :=
  (schedulePairs growth mix word).map Prod.fst

def parentW (growth mix : ℕ) (word : List (ℕ × ℕ)) : List ℕ :=
  (schedulePairs growth mix word).map Prod.snd

theorem passPairs_length (r : ℕ) : (passPairs r).length=r := by simp [passPairs]

theorem mixingPairs_succ (r k : ℕ) : mixingPairs r (k+1)=mixingPairs r k++passPairs r := by
  simp [mixingPairs,List.range_succ,List.flatMap_append]

theorem mixingPairs_length (r k : ℕ) : (mixingPairs r k).length=r*k := by
  induction k with
  | zero => simp [mixingPairs]
  | succ k ih => rw [mixingPairs_succ,List.length_append,ih,passPairs_length,Nat.mul_succ]

theorem schedulePairs_length (growth mix : ℕ) (word : List (ℕ × ℕ)) :
    (schedulePairs growth mix word).length=growth+(4+growth)*mix+word.length := by
  simp [schedulePairs,mixingPairs_length,Nat.add_assoc]

end EncodedSeedSchedule
