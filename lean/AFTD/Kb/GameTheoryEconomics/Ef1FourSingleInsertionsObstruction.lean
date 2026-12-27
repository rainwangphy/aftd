import AFTD.Prelude

/-!
# ef1_four_single_insertions_obstruction

Topic: fair_division   Node: 169c77857abc

Provenance: helper lemma. Local approach to OP-4560 using partial assignments as in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. Experiments 82751, 82753, 82763 and 82766 on three and four marked slots. The matching criterion works with any finite number of observers or slots.

Four agents rank four slots before and after a separate item is added to each slot. For each individual addition the slots have a perfect assignment of favorites. With all four additions at once there need not be an EF1 assignment if only the added items can be removed in comparisons.
-/

namespace EfInsertions

-- Experiment 82766. The fourth observer is indifferent on all eight entries.
def before : Fin 4 → Fin 4 → ℕ :=
  ![![4,6,3,1], ![5,1,7,3], ![4,1,3,7], ![0,0,0,0]]

def after : Fin 4 → Fin 4 → ℕ :=
  ![![0,2,7,5], ![2,0,4,6], ![2,0,6,5], ![0,0,0,0]]

-- The row indexed by k assigns agents to slots when only slot k is enlarged.
def assign : Fin 4 → Fin 4 → Fin 4 :=
  ![![1,2,3,0], ![0,2,3,1], ![2,0,3,1], ![1,2,3,0]]

def score (k i j : Fin 4) := if j = k then after i j else before i j

lemma inj : ∀ k i j : Fin 4, assign k i = assign k j → i = j := by
  decide +kernel

lemma best : ∀ k i j : Fin 4, score k i j ≤ score k i (assign k i) := by
  decide +kernel

def rival (i : Fin 4) : Fin 4 := if i = 0 then 2 else 3

lemma rejection : ∀ i s : Fin 4, i.val < 3 → s.val < 2 →
    after i s < after i (rival i) ∧ before i s < after i (rival i) ∧
    after i s < before i (rival i) := by
  decide +kernel

lemma castScore (k i j : Fin 4) :
    (if j = k then (after i j : ℝ) else (before i j : ℝ)) = (score k i j : ℝ) := by
  by_cases h : j = k <;> simp [score,h]

lemma noRoom : ∀ x y z : Fin 4, ¬ x.val < 2 → ¬ y.val < 2 → ¬ z.val < 2 →
    x = y ∨ x = z ∨ y = z := by
  decide +kernel

end EfInsertions

open EfInsertions in
theorem ef1_four_single_insertions_obstruction :
    ∃ base aug : Fin 4 → Fin 4 → ℝ,
      (∀ k : Fin 4, ∃ σ : Equiv.Perm (Fin 4), ∀ i j,
        (if j = k then aug i j else base i j) ≤
          (if σ i = k then aug i (σ i) else base i (σ i))) ∧
      (∀ i s : Fin 4, i.val < 3 → s.val < 2 → ∃ t,
        aug i s < aug i t ∧ base i s < aug i t ∧ aug i s < base i t) ∧
      ¬ ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧ ∀ i j,
        aug i j ≤ aug i (σ i) ∨ aug i j ≤ base i (σ i) ∨ base i j ≤ aug i (σ i) := by
  refine ⟨fun i j => (before i j : ℝ), fun i j => (after i j : ℝ), ?_, ?_, ?_⟩
  · intro k
    have hi : Function.Injective (assign k) := fun i j e => inj k i j e
    refine ⟨Equiv.ofBijective (assign k) ⟨hi,Finite.injective_iff_surjective.mp hi⟩,?_⟩
    intro i j
    change (if j = k then (after i j : ℝ) else (before i j : ℝ)) ≤
      (if assign k i = k then (after i (assign k i) : ℝ) else (before i (assign k i) : ℝ))
    rw [castScore,castScore]
    exact Nat.cast_le.mpr (best k i j)
  · intro i s hi hs
    obtain ⟨u,w,z⟩ := rejection i s hi hs
    exact ⟨rival i,Nat.cast_lt.mpr u,Nat.cast_lt.mpr w,Nat.cast_lt.mpr z⟩
  rintro ⟨σ,hi,pass⟩
  have avoids (i : Fin 4) (h : i.val < 3) : ¬ (σ i).val < 2 := by
    intro e
    obtain ⟨u,w,z⟩ := rejection i (σ i) h e
    rcases pass i (rival i) with g|g|g
    · exact u.not_ge (Nat.cast_le.mp g)
    · exact w.not_ge (Nat.cast_le.mp g)
    exact z.not_ge (Nat.cast_le.mp g)
  rcases noRoom _ _ _ (avoids 0 (by decide)) (avoids 1 (by decide)) (avoids 2 (by decide))
    with e|e|e
  · exact (by decide : (0 : Fin 4) ≠ 1) (hi e)
  · exact (by decide : (0 : Fin 4) ≠ 2) (hi e)
  exact (by decide : (1 : Fin 4) ≠ 2) (hi e)
