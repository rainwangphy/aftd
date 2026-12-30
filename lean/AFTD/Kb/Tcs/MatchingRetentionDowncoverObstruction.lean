import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction

/-!
# matching_retention_downcover_obstruction

Topic: combinatorics   Node: 9a138dcefee3

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Downset-cover obstruction, experiments 92493, 92495, 92497 and 92499.

For a saturated seven-site game six specific losers already block a downset of size at most 64 covering the losers by maximal masks outside the unions of two losses. Starting from the losses, every branch adjoining downsets of such supersets exceeds 64. In an eight-site saturated game, top 118 has no winning subset with remainder outside the unions of two losses.
-/

set_option maxRecDepth 5500
set_option maxHeartbeats 2800000
namespace Retain.DownCover
open Retain.Omissions

def P7 : ℕ := 340282346559299474075393568540536266944
def P8 : ℕ := 115792089210356247105542492644894754702418711912487867014419551648091561586880
def essential : List ℕ := [42,73,36,66,18,33]

/-- Encode masks which cannot be split into two losing sets. -/
def good (n a : ℕ) : ℕ :=
  let L := full n ^^^ a
  full n ^^^ (List.range (1 <<< n)).foldl (fun t x =>
    if L.testBit x then t ||| ((L <<< x) &&& cone n x) else t) 0

def below (n x : ℕ) : ℕ := rev n (cone n (((1 <<< n) - 1) ^^^ x))
def possible (x : ℕ) : List ℕ :=
  (List.range 128).filter fun y => (good 7 P7).testBit y && (x &&& y == x)
def tooLarge : List ℕ → ℕ → Bool
  | [], d => decide (64 < pop 7 d)
  | x::xs, d => decide (64 < pop 7 d) ||
      (possible x).all fun y => tooLarge xs (d ||| below 7 y)

def blocked : List ℕ → ℕ → Prop
  | [], d => 64 < pop 7 d
  | x::xs, d => 64 < pop 7 d ∨ ∀ y ∈ possible x, blocked xs (d ||| below 7 y)

lemma sound {xs : List ℕ} {d : ℕ} :
    tooLarge xs d = true → blocked xs d := by
  induction xs generalizing d with
  | nil => simp [blocked,tooLarge]
  | cons x xs ih =>
    simp only [tooLarge,blocked,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact fun h => h.imp_right fun t y hy => ih (t y hy)

end Retain.DownCover

open Retain.Omissions Retain.DownCover in
/-- For a saturated seven-site game six specific losers already block a downset of size at most 64 covering the losers by maximal masks outside the unions of two losses. Starting from the losses, every branch adjoining downsets of such supersets exceeds 64. In an eight-site saturated game, top 118 has no winning subset with remainder outside the unions of two losses. -/
theorem matching_retention_downcover_obstruction :
    (valid 7 P7 P7 P7 ∧ (∀ x ∈ essential, P7.testBit x = false) ∧
      blocked essential (full 7 ^^^ P7)) ∧
    (valid 8 P8 P8 P8 ∧ (pair 8 P8 P8).testBit 118 = true ∧
      P8 &&& rev 8 (good 8 P8) &&& below 8 118 = 0) := by
  refine ⟨⟨?_,?_,sound ?_⟩,?_,?_,?_⟩ <;> decide +kernel
