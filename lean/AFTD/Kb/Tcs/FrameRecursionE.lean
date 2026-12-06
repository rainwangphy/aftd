import AFTD.Prelude

/-!
# frame_recursion_E

Topic: combinatorics   Node: c033984a8223

Provenance: formalization of a published result. Source: arXiv:2612.00469 Theorem 4

The sequence E_k of candidate pool sizes in the frame recursion: E_1 = choose(R_1, 2) * r * (r-1), and recursively E_{k+1} = choose(R_{k+1}, 2) * E_k * (r - k - 1).
-/

/-- Candidate pool size sequence E_k in the frame recursion of arXiv:2612.00469 Theorem 4. -/
def frame_recursion_E (r : ℕ) (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => Nat.choose (R 1) 2 * r * (r - 1)
  | k + 1 => Nat.choose (R (k + 1)) 2 * frame_recursion_E r R k * (r - k - 1)
