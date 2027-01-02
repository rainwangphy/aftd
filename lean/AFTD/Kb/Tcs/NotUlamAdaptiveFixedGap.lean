import AFTD.Prelude

/-!
# not_ulam_adaptive_fixed_gap

Topic: combinatorics   Node: 7e73b4331318

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Rank sums in ulam_three_anticode. Extend the insertion-branch and paired-level arguments of ulam_cross_extension_deficit using the level slack of OP-2807. See state/campaigns/ulam_three_anticode/rank-game.md.

It is false that the following holds for every positive m and every list of distinct permutations of 0 through m+1, all placing 0 before m+1 and every two sharing an ordered triple. Suppose for every order of the m other labels, starting from [0,m+1] and inserting them in that order, the sum-plus-maximum recursion with terminal values the membership indicators has value (m+3)!/12. Then some one of the three gaps around 0 and m+1 has total weight (m+3)!/12 across the family, counting one plus the number of other letters in that gap.
-/

namespace UAdaptiveTest

abbrev Order := List ℕ

def before (w : Order) (i j : ℕ) := decide (w.idxOf i < w.idxOf j)

def same3 (u v : Order) : Bool :=
  u.any fun x => u.any fun y => before u x y && before v x y &&
    u.any fun z => before u y z && before v y z

def full (F : List Order) : Bool :=
  F.all fun u => F.all (same3 u)

def rowsOK (m : ℕ) (F : List Order) : Bool :=
  decide F.Nodup && F.all fun w => decide (w.Perm (List.range (m+2))) && before w 0 (m+1)

def play (F : List Order) : Order → Order → ℕ
  | [], w => if F.contains w then 1 else 0
  | x :: xs, w =>
    let scores := (List.range (w.length+1)).map fun i => play F xs (w.insertIdx i x)
    scores.sum + scores.foldl max 0

def allPeak (m : ℕ) (F : List Order) : Bool :=
  ((List.range m).map (fun i => i+1)).permutations'.all fun s =>
    decide (12 * play F s [0,m+1] = (m+3).factorial)

def delay (m : ℕ) (w : Order) : Fin 3 → ℕ
  | 0 => w.idxOf 0 + 1
  | 1 => w.idxOf (m+1) - w.idxOf 0
  | 2 => m + 2 - w.idxOf (m+1)

def claim := ∀ (m : ℕ) (F : List Order), 0 < m → rowsOK m F = true →
  full F = true → allPeak m F = true →
  ∃ i : Fin 3, 12 * (F.map (fun w => delay m w i)).sum = (m+3).factorial

def exampleRows : List Order :=
[[0,1,2,3,4],[0,1,2,4,3],[0,1,3,2,4],[0,1,3,4,2],[0,1,4,2,3],[0,2,1,3,4],
 [0,2,1,4,3],[0,2,3,1,4],[0,2,3,4,1],[0,3,1,2,4],[0,3,1,4,2],[0,3,2,1,4],
 [1,0,2,3,4],[2,0,1,3,4],[2,0,3,1,4],[2,3,0,1,4],[3,0,1,2,4],[3,0,2,1,4]]

end UAdaptiveTest
open UAdaptiveTest
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

theorem not_ulam_adaptive_fixed_gap : ¬ UAdaptiveTest.claim := by
  intro h
  have h₁ : rowsOK 3 exampleRows = true := by decide
  have h₂ : full exampleRows = true := by decide
  have h₃ : allPeak 3 exampleRows = true := by decide
  have h₄ := h 3 exampleRows (by decide) h₁ h₂ h₃
  revert h₄
  decide
