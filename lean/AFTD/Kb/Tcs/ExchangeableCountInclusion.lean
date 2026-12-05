import AFTD.Prelude

/-!
# exchangeable_count_inclusion

Topic: online_algorithms   Node: 9db000e1f0b5

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Sum the mass of a count-symmetric law over supersets of j fixed items from N coordinates. The input weight is the mass per subset of a given size.
-/

open Finset

noncomputable def exchangeable_count_inclusion (N j : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ h∈range (N+1), if j≤ h then ((N-j).choose (h-j):ℝ)*w h else 0
