import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.StableCompressionOfClassCardLtTwoPow
import AFTD.Kb.Tcs.ClassCardLeOfTraceNoClashTeaching

/-!
# stable_compression_le_trace_no_clash_teaching_log

Topic: learning   Node: 0b18d06c9ab8

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); a bound for every p that loses a factor logarithmic in n/p against the conjectured 2p.

Let X be a finite set with n elements, H a set of functions X → Bool, and p, k natural numbers with p ≤ n and C(n,p) < 2^(k+1). If has_trace_no_clash_teaching H p, then has_stable_sample_compression H (p + k). A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H. has_trace_no_clash_teaching H p means: for every finite U ⊆ X separately, there is a map T from functions U → Bool to finite subsets of U such that, over the restrictions of members of H to U, every T(g) has at most p points and any two distinct restrictions g, h differ at some point of T(g) ∪ T(h).
-/

theorem stable_compression_le_trace_no_clash_teaching_log {X : Type*} [Fintype X] (H : Set (X → Bool)) (p k : ℕ)
    (hp : p ≤ Fintype.card X) (ht : has_trace_no_clash_teaching H p)
    (hk : (Fintype.card X).choose p < 2 ^ (k + 1)) : has_stable_sample_compression H (p + k) := by
  refine stable_compression_of_class_card_lt_two_pow H (p + k) ?_
  refine (class_card_le_of_trace_no_clash_teaching H p hp ht).trans_lt ?_
  rw [show p + k + 1 = (k + 1) + p by ring, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
