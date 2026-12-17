import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.StableCompressionFailureShattersOfCardLePowAddOne
import AFTD.Kb.Tcs.ParityStableCompressionGap
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation

/-!
# stable_compression_le_two_mul_trace_teaching_small_class

Topic: learning   Node: d1c4f6972da6

Provenance: original. Related work: OP-3800, motivated by arXiv:2612.23478 Lemma 39 and Theorem 2, and arXiv:2612.21318 Proposition 2. These give lower bounds via teaching. A full trace on 2p+1 coordinates would need teaching budget greater than p by counting all single flips. Use the near-threshold shattering theorem.

For any finite X and binary class H on X with projected no-clash teaching budget p and at most 2^(2p+1)+1 concepts, H has a stable learner of size 2p. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each realizable labeled sample S. Some subset of at most k labeled examples in S preserves the entire prediction under every deletion of the other examples. Predictions may lie outside the class.
-/

theorem stable_compression_le_two_mul_trace_teaching_small_class {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (p : ℕ) (ht : has_trace_no_clash_teaching H p)
    (N : H.ncard ≤ 2^(2*p+1)+1) : has_stable_sample_compression H (2*p) := by
  classical
  by_contra bad
  obtain ⟨U,u,z⟩ := stable_compression_failure_shatters_of_card_le_pow_add_one H _ N bad
  obtain ⟨T,a,b⟩ := ht U
  rw [z] at a b
  have c := StablePuncture.fullTeaching (p:=p) T (fun h => a h (Set.mem_univ _))
    (fun g h => b g (Set.mem_univ _) h (Set.mem_univ _))
  rw [Fintype.card_coe,u] at c
  omega
