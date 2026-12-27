import AFTD.Prelude

/-!
# ef1_six_balanced_class_obstruction

Topic: fair_division   Node: 1785cf341511

Provenance: helper lemma. Limitation of the remainder-count method for OP-4560, extending the two-type approach of ef1_two_types_arbitrary_values. Computed in experiment 82660. Six agents, with a restriction on allocations.

There are two explicit valuations on subsets of three types, used by three agents each. For one copy each of types 0 and 1 and five copies of type 2, no complete allocation giving at most one of each type to each agent is EF1 with one deletion total per comparison. This tests a restriction on allocations.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace EfCube
abbrev Bag := Finset (Fin 3)

/-- Types 0 and 1 each occur once. The five copies of type 2 go to
five distinct agents, so l is the unique agent without type 2. -/
def slot (i j l k : Fin 6) : Bag :=
  let a : Bag := if k = i then {0} else ∅
  let b : Bag := if k = j then {1} else ∅
  let c : Bag := if k = l then ∅ else {2}
  a ∪ (b ∪ c)

def groupA (k : Fin 6) : Bool := decide (k.val < 3)

def mask (s : Bag) : ℕ :=
  (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 2 else 0) + (if 2 ∈ s then 4 else 0)

def rank (p : Bool) (s : Bag) : ℕ :=
  let row : List ℕ := if p then [3,7,4,6,2,5,1,0] else [3,7,2,6,0,5,1,4]
  row.getD (mask s) 0

noncomputable def value (p : Bool) (s : Bag) : ℝ := rank p s

/-- The copies on opposite sides are distinct items even when of the same type.
Deleting one item therefore changes only one of the two bundles. -/
def Pass (p : Bool) (s t : Bag) : Prop :=
  value p t ≤ value p s ∨
    (∃ g ∈ s, value p t ≤ value p (s.erase g)) ∨
    (∃ g ∈ t, value p (t.erase g) ≤ value p s)

lemma spare : ∀ (p : Bool) (i j : Fin 6), ∃ k, k ≠ i ∧ k ≠ j ∧ groupA k = p := by
  decide +kernel

lemma failures :
    ¬ Pass true {2} {0} ∧ ¬ Pass true {2} {1} ∧ ¬ Pass true {2} {0,1} ∧
    ¬ Pass false {2} {0,1,2} ∧ ¬ Pass true {1,2} {0,2} ∧ ¬ Pass false {1,2} ∅ := by
  simp only [Pass,value,Nat.cast_le]
  decide +kernel

end EfCube

open EfCube in
theorem ef1_six_balanced_class_obstruction :
    ¬ ∃ i j l : Fin 6, ∀ k r : Fin 6, Pass (groupA k) (slot i j l k) (slot i j l r) := by
  rintro ⟨i,j,l,h⟩
  obtain ⟨a,b,ab,abc,ac,nilSlot⟩ := failures
  by_cases ij : i = j
  · subst j
    by_cases il : i = l
    · subst l
      obtain ⟨k,ki,_,f⟩ := spare true i i
      apply ab
      simpa [slot,ki,f] using h k i
    obtain ⟨k,ki,kl,f⟩ := spare false i l
    apply abc
    simpa [slot,ki,kl,il,f,Finset.insert_comm] using h k i
  obtain ⟨k,ki,kj,f⟩ := spare true i j
  by_cases il : i = l
  · subst l
    apply a
    simpa [slot,ki,kj,ij,f] using h k i
  by_cases jl : j = l
  · subst l
    apply b
    simpa [slot,ki,kj,Ne.symm ij,f] using h k j
  -- Both marked agents have a copy of type 2, and l has nothing.
  cases g : groupA j
  · apply nilSlot
    simpa [slot,Ne.symm ij,jl,Ne.symm il,Ne.symm jl,g] using h j l
  apply ac
  simpa [slot,ij,Ne.symm ij,il,jl,g] using h j i
