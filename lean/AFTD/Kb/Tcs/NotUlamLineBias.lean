import AFTD.Prelude
import AFTD.Kb.Tcs.NotUlamPrefixEnergy

/-!
# not_ulam_line_bias

Topic: combinatorics   Node: 8cc8c460f00c

Provenance: original. Related work: OP-4544, IN-4040. Auxiliary obstructions for common length three in arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/rank-routes.md and first-witness.md. The papers do not assert the auxiliary conjectures.

It is false that for every natural n≥2 and map H from lists of natural numbers to Booleans with UOddPrefix.odd n H true, ULineBias.singles n H times (n+1)! is at most ULineBias.lines n H times (2n−1)!. Odd means opposite values on every permutation of the first n letters and its reverse. Give true sign 1 and false sign −1. Lines sums n plus squared sign sum over nonconstant insertion lines, once per missing letter and order of the others. Singles sums over labels i and zero-based ranks j,k the product of the sign sums for i at j and for i at k times binom(j+k,j) binom(2(n−1)−j−k,n−1−j).
-/

open UOddPrefix
namespace ULineBias

def balance (H : Row → Bool) (L : List Row) : ℤ :=
  (L.map fun w => if H w then (1:ℤ) else -1).sum

def cost (n : ℕ) (H : Row → Bool) (i : ℕ) (w : Row) : ℤ :=
  let L := (List.range n).map fun j => w.take j ++ [i] ++ w.drop j
  let b := balance H L
  if b.natAbs = n then 0 else (n:ℤ) + b^2

def lines (n : ℕ) (H : Row → Bool) : ℤ :=
  ((List.range n).map fun i =>
    ((((List.range n).erase i).permutations').map (cost n H i)).sum).sum

def coeff (n : ℕ) (H : Row → Bool) (i j : ℕ) : ℤ :=
  balance H ((rows n).filter (fun w => w.idxOf i == j))

def kernel (n j k : ℕ) : ℤ :=
  ((j+k).choose j : ℤ) * (2*(n-1)-j-k).choose (n-1-j)

def singles (n : ℕ) (H : Row → Bool) : ℤ :=
  ((List.range n).map fun i => ((List.range n).map fun j =>
    ((List.range n).map fun k =>
      coeff n H i j * coeff n H i k * kernel n j k).sum).sum).sum

def late (w : Row) : Bool := decide (2 ≤ w.idxOf 3)

end ULineBias
open ULineBias

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

theorem not_ulam_line_bias :
    ¬ (∀ (n : ℕ) (H : UOddPrefix.Row → Bool), 2 ≤ n → UOddPrefix.odd n H = true →
      ULineBias.singles n H * (n+1).factorial ≤
      ULineBias.lines n H * (2*n-1).factorial) := by
  intro h
  have p : UOddPrefix.odd 4 late = true := by decide
  have a : ULineBias.lines 4 late = 48 := by decide
  have b : ULineBias.singles 4 late = 3264 := by decide
  have z := h 4 late (by decide) p
  rw [a,b] at z
  revert z
  decide
