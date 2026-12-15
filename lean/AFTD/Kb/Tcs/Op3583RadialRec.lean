import AFTD.Prelude

/-!
# op3583_radial_rec

Topic: combinatorics   Node: c9c23d44fb7a

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

Recursive pair of a monic radial polynomial and its first derivative, with j = p − l and b = 2p+d−3 in the distance expansion. The initial pair is (1,0). The recurrence is used for b ≥ 2j−1.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable def op3583_radial_rec (j : ℕ) : ℝ → ℝ → ℝ × ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ → ℝ × ℝ)
    (fun _ _ => (1,0)) (fun k F b t =>
      ((b*t*(F (b-2) t).1 - (t^2-1)*(F (b-2) t).2) / (b-k),
       ((k:ℝ)+1)*(F (b-2) t).1)) j
