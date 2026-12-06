import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedPair
import AFTD.Kb.Tcs.FrameRecursionE

/-!
# frame_recursion_s

Topic: combinatorics   Node: 3f2a152966dd

Provenance: formalization of a published result. Source: arXiv:2612.00469 Theorem 4

The sequence s_k of admitted elements lower bounds in the frame recursion: s_1 = bp(R_1, r), and recursively s_{k+1} = bp(s_k * R_{k+1}, E_k).
-/

/-- Admitted elements lower bound sequence s_k in the frame recursion of arXiv:2612.00469 Theorem 4. -/
def frame_recursion_s (r : ℕ) (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => balanced_pair (R 1) r
  | k + 1 => balanced_pair (frame_recursion_s r R k * R (k + 1)) (frame_recursion_E r R k)
