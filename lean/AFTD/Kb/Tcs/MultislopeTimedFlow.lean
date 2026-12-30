import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeTimedBill

/-!
# multislope_timed_flow

Topic: online_algorithms   Node: 610f658e09c8

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

For a level list d through m, ratio R and additive allowance δ, there are finitely many labels on each forward arc i to j through m, with nonnegative masses w and local times u between 0 and d(i+1)−d(i). Total mass leaving i<m equals 1 at zero and total incoming mass elsewhere. At every x between 0 and d(m) the timed bill is at most Rx+δ.
-/

def multislope_timed_flow (m : ℕ) (d : ℕ → ℝ) (R δ : ℝ) : Prop :=
  ∃ (K : ℕ) (w u : ℕ → ℕ → Fin K → ℝ),
    (∀ i j, i < j → j ≤ m → ∀ a, 0 ≤ w i j a ∧ 0 ≤ u i j a ∧
      u i j a ≤ d (i+1) - d i) ∧
    (∀ i, i < m → (∑ j ∈ Finset.Ioc i m, ∑ a, w i j a) =
      (if i = 0 then 1 else ∑ k ∈ Finset.range i, ∑ a, w k i a)) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ d m → multislope_timed_bill m d w u x ≤ R * x + δ
