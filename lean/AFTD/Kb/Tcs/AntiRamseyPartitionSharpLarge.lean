import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionLargeStability
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.IsRainbowPartitionFree

/-!
# anti_ramsey_partition_sharp_large

Topic: combinatorics   Node: e71d522a4986

Provenance: formalization of a published result. Source: AFTD OP-4114, arXiv:2612.30376 Question 6.1 and Sections 4–5. Large-order route from Sections 2–3 of https://sarveshkapre.com/papers/rainbow-partitions/rainbow-partitions.pdf (26 December 2026), with discrete shadow and layer estimates. Special case r ≥ 840 of Theorem 1 of the December preprint, obtained from a strengthened stability estimate.

For r at least 840 the anti-Ramsey partition number is at most binom(r−1,ceil(r/2)) plus the cyclic zero-sum parameter at ceil(r/2).
-/

theorem anti_ramsey_partition_sharp_large (r : ℕ) (hr : 840 ≤ r) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  unfold anti_ramsey_partition_number
  let S := {c : ℕ | ∃ f : {s : Finset (Fin r) // s.Nonempty ∧ s ≠ Finset.univ} → Fin c,
    Function.Surjective f ∧ is_rainbow_partition_free (α := Fin r) f}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,csSup_empty]
    exact Nat.zero_le _
  refine csSup_le h ?_
  rintro c ⟨f,sur,hf⟩
  have e := anti_ramsey_partition_large_stability hr f sur hf
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans e) (by omega)
