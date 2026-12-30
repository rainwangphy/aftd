import AFTD.Prelude

/-!
# multislope_timed_bill

Topic: online_algorithms   Node: a25f0dc1eef2

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

For each arc from i to j with i<j≤m and each of K departure labels, sum its mass times the rent min(u,max(0,x−d(i))) plus the price d(j) if d(i)+u≤x. Here u is the local departure time for that arc and label. Both charges are weighted by the arc mass.
-/

noncomputable def multislope_timed_bill {K : ℕ} (m : ℕ) (d : ℕ → ℝ)
    (w u : ℕ → ℕ → Fin K → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ioc i m, ∑ a : Fin K,
    w i j a * (min (u i j a) (max 0 (x - d i)) + if d i + u i j a ≤ x then d j else 0)
