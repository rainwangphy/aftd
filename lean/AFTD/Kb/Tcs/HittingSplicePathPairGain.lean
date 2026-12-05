import AFTD.Prelude

/-!
# hitting_splice_path_pair_gain

Topic: graphs   Node: db4ce4665004

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

For a path with positions zero through t carrying a core with m edges at position a, compare it with the core at position zero. Sum over i<j the absolute directed half-difference between positions after the move minus that before the move. The offset at position i is i(i−t)+a(t−a)+m|i−a|. The sum is rational.
-/

open Finset
namespace SpliceLine
def coord (m t a i : ℕ) : ℚ :=
  (i:ℚ)*(i-t) + (a:ℚ)*(t-a) + (m:ℚ)*|(i:ℚ)-a|

def pairs (t : ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (t+1), ∑ i ∈ range j, f i j

def signedStep (t a i j : ℕ) : ℚ :=
  (if t ≤ i+j then (1:ℚ) else -1) * ((min j a : ℕ) - (min i a : ℕ) : ℚ)

def diagonalWeight (n : ℕ) : ℚ :=
  let k : ℚ := (((n+1)/2 : ℕ) : ℚ)
  k * (n+1-k)

def band (m t : ℕ) : ℚ :=
  2 * ∑ s ∈ range m, if s=0 then 0 else ((m:ℚ)-s) * diagonalWeight (t-s)

def baseline (m t a : ℕ) : ℚ :=
  2*(m:ℚ)*(∑ l ∈ range a, ((l:ℚ)+1)*(2*((l:ℚ)+1)-t))

def mixed (m t a : ℕ) (z : ℚ) : ℚ :=
  ((m:ℚ)+t)*a*((t:ℚ)-a) + ∑ i ∈ range (t+1), (|z-coord m t 0 i|-|z-coord m t a i|)
end SpliceLine

def hitting_splice_path_pair_gain (m t a : ℕ) : ℚ := SpliceLine.pairs t (fun i j =>
    |SpliceLine.coord m t 0 j-SpliceLine.coord m t 0 i|-
    |SpliceLine.coord m t a j-SpliceLine.coord m t a i|)
