import AFTD.Prelude

/-!
# matching_retention_pair_sum_loss

Topic: combinatorics   Node: 3bc194c59c9a

Provenance: helper lemma. IN-3377, IN-3305, OP-4566. Mutual activation test in collapse-sum.md, experiment 91025. Intermediate inequality for the approach to arXiv:1801.05471 Conjecture 3.

For the nine profiles of Retain.PairSum on groups I,J,D,Z of sizes 2,2,8,11, three winners fit exactly when the complementary profile loses. The system has rank three with I and J minimal edges. Count once per choice of the prescribed singleton in each pair. On D and Z the gaps between reflected and disjoint counts are 8680−1560 and 15915−1981. When the entire other pair is available the analogous gaps at residual rank two are 257292−253062 and 18901−2115. Thus the sum of the two gaps strictly decreases under mutual activation.
-/

namespace Retain.PairSum

abbrev Profile := ℕ → ℕ → ℕ → ℕ → Bool

def step (P : Profile) (i j d z : ℕ) : Bool :=
  (decide (7 ≤ d ∧ 3 ≤ z) && P i j (d-7) (z-3)) ||
  (decide (8 ≤ d) && P i j (d-8) z) ||
  (decide (1 ≤ j ∧ 1 ≤ d) && P i (j-1) (d-1) z) ||
  (decide (1 ≤ j ∧ 9 ≤ z) && P i (j-1) d (z-9)) ||
  (decide (2 ≤ j) && P i (j-2) d z) ||
  (decide (1 ≤ i ∧ 7 ≤ d) && P (i-1) j (d-7) z) ||
  (decide (1 ≤ i ∧ 6 ≤ z) && P (i-1) j d (z-6)) ||
  (decide (1 ≤ i ∧ 1 ≤ j ∧ 3 ≤ z) && P (i-1) (j-1) d (z-3)) ||
  (decide (2 ≤ i) && P (i-2) j d z)

def one := step (fun _ _ _ _ => true)
def two := step one
def three := step two

def saturated (i : ℕ) : Bool :=
  (List.range 3).all fun j => (List.range 9).all fun d => (List.range 12).all fun z =>
    three i j d z != one (2-i) (2-j) (8-d) (11-z)

def weight (P : ℕ → ℕ → Bool) : ℕ :=
  ((List.range 9).map fun d => Nat.choose 8 d *
    ((List.range 12).map fun z => if P d z then Nat.choose 11 z else 0).sum).sum

def mass (P : ℕ → ℕ → ℕ → Bool) : ℕ :=
  ((List.range 3).map fun j => Nat.choose 2 j * weight (P j)).sum

def low (i j : ℕ) := weight fun d z => one 0 0 d z && one i j (8-d) (11-z)
def activeI := mass fun j d z => two 0 j d z && one 1 (2-j) (8-d) (11-z)
def activeJ := mass fun i d z => two i 0 d z && one (2-i) 1 (8-d) (11-z)
def apartI := mass (three 1)
def apartJ := mass fun i => three i 1

end Retain.PairSum

open Retain.PairSum in
/-- Two minimal pairs in a saturated system of matching number three have smaller total gap after each is tested on the ground enlarged by the other. The count uses one orientation per pair. The low and enlarged gaps sum to 21054 and 21016 respectively. -/
theorem matching_retention_pair_sum_loss :
    saturated 0 = true ∧ saturated 1 = true ∧ saturated 2 = true ∧
    three 2 2 8 11 = true ∧ step three 2 2 8 11 = false ∧
    one 2 0 0 0 = true ∧ one 0 2 0 0 = true ∧
    one 1 0 0 0 = false ∧ one 0 1 0 0 = false ∧
    low 1 0 = 8680 ∧ weight (two 1 0) = 1560 ∧
    low 0 1 = 15915 ∧ weight (two 0 1) = 1981 ∧
    activeI = 257292 ∧ apartI = 253062 ∧ activeJ = 18901 ∧ apartJ = 2115 ∧
    (activeI - apartI) + (activeJ - apartJ) <
      (low 1 0 - weight (two 1 0)) + (low 0 1 - weight (two 0 1)) := by
  have h₁ : low 1 0 = 8680 := by decide +kernel
  have h₂ : weight (two 1 0) = 1560 := by decide +kernel
  have h₃ : low 0 1 = 15915 := by decide +kernel
  have h₄ : weight (two 0 1) = 1981 := by decide +kernel
  have h₅ : activeI = 257292 := by decide +kernel
  have h₆ : apartI = 253062 := by decide +kernel
  have h₇ : activeJ = 18901 := by decide +kernel
  have h₈ : apartJ = 2115 := by decide +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
    decide
