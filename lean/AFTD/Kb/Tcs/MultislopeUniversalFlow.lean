import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeLevelFlow

/-!
# multislope_universal_flow

Topic: online_algorithms   Node: d7e0587c0176

Provenance: original. Related work: Tylor Meng, arXiv:2612.13287, §7, Randomized algorithms, and Theorem 5.4. https://arxiv.org/pdf/2612.13287#page=25 The logarithmic flow formulation is proposed here.

For natural n and real R, require multislope_level_flow m d R for every integer m from 1 through n and every sequence d of reals on the naturals with d(0)=0 and d(i)<d(j) whenever i<j≤m. Entries beyond m are arbitrary.
-/

def multislope_universal_flow (n : ℕ) (R : ℝ) : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ n →
    ∀ d : ℕ → ℝ, d 0 = 0 → (∀ i j, i < j → j ≤ m → d i < d j) →
      multislope_level_flow m d R
