import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.StableCompressionOfDomainCardLeTwoMul

/-!
# stable_compression_le_two_mul_trace_teaching_small_domain

Topic: learning   Node: 0950c883d188

Provenance: original. Related work: AFTD open problem OP-3800 (a question raised here, building on arXiv:2612.23478, Lemma 39 and Theorem 2); its case |X| ≤ 4p.

Let X be a finite set, H a set of functions X → Bool and p a natural number. If X has at most 4p elements, then has_stable_sample_compression H (2p). (No teaching hypothesis is needed in this range.) A sample is a finite set S of labelled examples (x,b) in X × Bool; it is realizable by H if some h in H has h(x) = b for every (x,b) in S. has_stable_sample_compression H k means: there is one map A from finite sets of labelled examples to functions X → Bool such that for every sample S realizable by H, A(S) agrees with every example of S, and some C ⊆ S with at most k examples satisfies A(R) = A(S) for every R with C ⊆ R ⊆ S. A(S) need not lie in H.
-/

theorem stable_compression_le_two_mul_trace_teaching_small_domain {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (p : ℕ) (hX : Fintype.card X ≤ 4 * p) :
    has_stable_sample_compression H (2 * p) := stable_compression_of_domain_card_le_two_mul H (2 * p) (by omega)
