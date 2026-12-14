import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftNextDropIff

/-!
# lu_shift_run_stable

Topic: graphs   Node: b8833e0c6c61

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Over a field with 2 nonzero, fix n ≥ 3, K nonzero and any state (B,P). If all shifts at indices 0 through n−3 inclusive have first degree n−1, every nonnegative shift has first degree n−1.
-/

open Polynomial LUShift in
theorem lu_shift_run_stable {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    {n : ℕ} {K : F} {B P : F[X]} (hn : 3 ≤ n) (hk : K ≠ 0)
    (h : State n K B P)
    (run : ∀ i ≤ n-3, ((shift n K)^[i] (B,P)).1.natDegree=n-1) :
    ∀ i : ℕ, ((shift n K)^[i] (B,P)).1.natDegree=n-1 := by
  intro i
  induction i generalizing B P with
  | zero => exact run 0 (Nat.zero_le _)
  | succ i ih =>
    have last : ((shift n K)^[n-3+1] (B,P)).1.natDegree=n-1 := by
      by_contra bad
      obtain ⟨f,g,_,_,_,df,_⟩ := (lu_shift_next_drop_iff h2 hn hk h
        (show n-3 ≤ n-2 by omega) run).mp bad
      omega
    rw [Function.iterate_succ_apply]
    apply ih (h.shifted hk)
    intro t ht
    rw [← Function.iterate_succ_apply]
    rcases ht.eq_or_lt with he|he
    · rwa [he]
    · exact run _ (by omega)
