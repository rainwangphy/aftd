import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NotEpmmsSafeAcceptedPairDeletion

/-!
# not_epmms_rejected_triple_divider

Topic: fair_division   Node: d4fc519e3101

Provenance: original. Related work: OP-3130, experiments 72157, 72158, 72159, 72160, 72162. Test of extending the rejected-pair reduction of arXiv:2612.28336, Section 4.2, via a cost bound. The three-agent list test is the one used for the earlier accepted-pair obstruction.

The following universal divider principle is false. For any two lists x,r of natural numbers with every entry of x ++ r positive, assume x has length three, optionsOfSize (x ++ r) 1 and optionsOfSize (x ++ r) 2 are both empty lists, and acceptsThree x r is false. Also assume there exists a pair p in divides (x ++ r) and a pair q in divides p.2 such that each of p.1, q.1, q.2 has sum at least x.sum. The principle would assert that (divides r).any (bothRest x) equals true. Here lists represent item values, divides gives ordered bipartitions, and bothRest checks that both parts are acceptable to the voter for three agents with x restored.
-/

set_option maxHeartbeats 3000000
open E3130

def E3130.bothRest (x : List ℕ) (p : List ℕ × List ℕ) : Bool :=
  acceptsThree p.1 (x ++ p.2) && acceptsThree p.2 (x ++ p.1)

theorem not_epmms_rejected_triple_divider :
    ¬ (∀ x r : List ℕ, (∀ a ∈ x ++ r, 0 < a) → x.length = 3 →
      optionsOfSize (x ++ r) 1 = [] → optionsOfSize (x ++ r) 2 = [] →
      acceptsThree x r = false →
      (∃ p ∈ divides (x ++ r), ∃ q ∈ divides p.2,
        x.sum ≤ p.1.sum ∧ x.sum ≤ q.1.sum ∧ x.sum ≤ q.2.sum) →
      (divides r).any (bothRest x) = true) := by
  intro h
  let x : List ℕ := [10,6,5]
  let r : List ℕ := [9,8,8,8,8,2]
  have h1 : optionsOfSize (x ++ r) 1 = [] := by unfold x r; decide +kernel
  have h2 : optionsOfSize (x ++ r) 2 = [] := by unfold x r; decide +kernel
  have ha : acceptsThree x r = false := by unfold x r; decide +kernel
  have hb : (divides r).any (bothRest x) = false := by unfold x r; decide +kernel
  have e := h x r (by simp [x,r]) rfl h1 h2 ha
    ⟨([10,9,2],[6,5,8,8,8,8]),by unfold x r; decide +kernel,
     ([6,8,8],[5,8,8]),by decide +kernel,by unfold x; decide⟩
  exact Bool.false_ne_true (hb.symm.trans e)
