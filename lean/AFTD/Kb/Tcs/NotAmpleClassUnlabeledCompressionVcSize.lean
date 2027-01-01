import AFTD.Prelude
import AFTD.Kb.Tcs.NotAmpleSaturatedQueries
import AFTD.Kb.Tcs.AdmitsUnlabeledCompressionInto
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass

/-!
# not_ample_class_unlabeled_compression_vc_size

Topic: learning   Node: 271fa63cbd6f

Provenance: original. Related work: Refutation of the unlabeled compression alternative of arXiv:2612.41877, Question 5.2, p. 9, with the decoder of Definition 2.1. OP-4774, IN-3821. The 500-coordinate example at VC dimension 52 uses the two implication cycles of OP-4584 and the new nested product construction. No restriction to representations, proper outputs or shattered messages.

The following universal assertion is false. For every finite type X in Type 0 with decidable equality, every ample Boolean class C on X and every natural number d at least four such that C shatters a set of size d and none larger, there exists one decoder from subsets of X to arbitrary Boolean words such that every member of C on every query Y is matched on Y by the output of a subset of Y of cardinality at most d.
-/

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem not_ample_class_unlabeled_compression_vc_size : ¬ (
    ∀ {X : Type} [Fintype X] [DecidableEq X] (C : Finset (X → Bool)) (d : ℕ),
    4 ≤ d → is_ample_class C →
    (∃ S : Finset X, concept_class_shatters C S ∧ S.card = d) →
    (∀ S : Finset X, concept_class_shatters C S → S.card ≤ d) →
    admits_unlabeled_compression_into C d Set.univ) := by
  intro all
  apply not_ample_saturated_queries
  intro X t u C d hd ha he hb
  obtain ⟨f,_,hf⟩ := all C d hd ha he hb
  exact ⟨f,fun Y _ w hw => hf w hw Y⟩
