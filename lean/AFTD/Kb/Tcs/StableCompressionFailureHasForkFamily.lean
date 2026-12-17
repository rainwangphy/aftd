import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.TraceNoClashTeachingOneStableTwo
import AFTD.Kb.Tcs.OrderedSampleRulesIffNoForkFamily

/-!
# stable_compression_failure_has_fork_family

Topic: learning   Node: 5bfaf45d5ef8

Provenance: helper lemma. OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. Apply the ordered-rule characterization and the existing conversion from a list of rules to a stable learner. The converse for unrestricted stable learners is not assumed.

If a binary class H on a finite domain has no stable learner of size k, then there is a nonempty family F of realizable (k+1)-example samples. Every k-subset C of a member admits some new coordinate x for which both C augmented by (x,false) and C augmented by (x,true) belong to F. For every subset C of any member, at least 2^(k+1−|C|) words in H extend C. A stable learner of size k predicts a total binary function extending each sample consistent with some member of the class. Some subset of at most k labeled examples preserves this prediction under every deletion of other examples. The prediction may lie outside the class.
-/

open scoped Classical in

theorem stable_compression_failure_has_fork_family {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (k : ℕ) (h : ¬has_stable_sample_compression H k) :
    ∃ F : Finset (Finset (X × Bool)), F.Nonempty ∧
      (∀ S∈F, S.card=k+1 ∧ is_realizable_sample H S) ∧
      (∀ S∈F, ∀ C : Finset (X × Bool), C⊆S → C.card=k →
        ∃ x : X, ∀ b : Bool, (x,b)∉C ∧ insert (x,b) C ∈ F) ∧
      ∀ S∈F, ∀ C : Finset (X × Bool), C⊆S →
        2^(k+1-C.card) ≤ {w ∈ H | ∀ e∈C, w e.1=e.2}.ncard := by
  classical
  have t : ¬ ¬ ∃ F, SampleFork.Family H k F ∧
      ∀ S∈F,∀ C : Finset (X × Bool), C⊆S → 2^(k+1-C.card) ≤ (SampleFork.versions H C).ncard := by
    intro a
    obtain ⟨L,b,c⟩ := (ordered_sample_rules_iff_no_fork_family H k).mpr a
    exact h (TraceTeachingStable.stable_of_rules H k L b c)
  obtain ⟨F,⟨ne,r,f⟩,v⟩ := not_not.mp t
  exact ⟨F,ne,r,f,v⟩
