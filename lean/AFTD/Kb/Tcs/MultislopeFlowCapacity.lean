import AFTD.Prelude

/-!
# multislope_flow_capacity

Topic: online_algorithms   Node: cf299c8377f8

Provenance: helper lemma. Helper for randomized_multislope_ski_level_flow_iff (OP-3626), arXiv:2612.13287 §7. The level game with measure-valued flows is in https://research.luminaryoddities.org/LO-2026-0497/v/1. The finite logarithmic test builds on AFTD’s OP-3377 technique note.

In a nonnegative unit flow on the ordered vertices from zero through m, the total outgoing mass at each i<m is at most one.
-/

theorem multislope_flow_capacity {m : ℕ} (p : ℕ → ℕ → ℝ)
    (hp : ∀ i j, i < j → j ≤ m → 0 ≤ p i j)
    (hb : ∀ i, i < m → (∑ j ∈ Finset.Ioc i m, p i j) =
      (if i = 0 then 1 else ∑ k ∈ Finset.range i, p k i))
    (i : ℕ) (hi : i < m) : (∑ j ∈ Finset.Ioc i m, p i j) ≤ 1 := by
  open Finset in
    have cut (n : ℕ) (hn : n < m) :
        (∑ k ∈ range (n+1), ∑ j ∈ Ioc n m, p k j) = 1 := by
      induction n with
      | zero => simpa using hb 0 hn
      | succ n ih =>
        have ht (k : ℕ) : (∑ j ∈ Ioc n m, p k j) =
            p k (n+1) + ∑ j ∈ Ioc (n+1) m, p k j := by
          rw [← sum_Ioc_consecutive _ (Nat.le_succ n) hn.le, Nat.Ioc_succ_singleton, sum_singleton]
        rw [sum_range_succ, hb _ hn, if_neg (Nat.succ_ne_zero _), add_comm, ← sum_add_distrib]
        simpa only [ht] using ih (by omega)
    rw [← cut i hi]
    refine single_le_sum (f := fun k => ∑ j ∈ Ioc i m, p k j) ?_ (mem_range.mpr (Nat.lt_succ_self i))
    intro k hk
    refine sum_nonneg fun j hj => hp k j ?_ (mem_Ioc.mp hj).2
    exact lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) (mem_Ioc.mp hj).1
