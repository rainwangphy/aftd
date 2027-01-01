import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteUpsetCountsMatch
import AFTD.Kb.Tcs.OddPrimeOfAnchorPerm
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.OddLabelAnchors
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_of_upset_counts

Topic: graphs   Node: 60834d54077c

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Suppose a maps every prime r with 3r < 2n to a prime. Suppose also that every upward closed predicate on finite sets of natural numbers holds on at most as many odd_label_anchors a i as input prime factor sets of i+1, counting indices in Fin n. Then any graph of order n on Fin n with a prime labeling has an odd prime labeling.
-/

open Classical in
theorem odd_prime_of_upset_counts {n : ℕ} (a : ℕ → ℕ)
    (ha : ∀ r : ℕ, r.Prime → 3 * r < 2 * n → (a r).Prime)
    (hc : ∀ U : Finset ℕ → Prop, Monotone U →
      (Finset.univ.filter fun i : Fin n => U (odd_label_anchors a i)).card ≤
      (Finset.univ.filter fun i : Fin n => U (i.val + 1).primeFactors).card)
    (G : SimpleGraph (Fin n))
    (h : ∃ f : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime ((f i).val + 1) ((f j).val + 1)) :
    ∃ g : Equiv.Perm (Fin n), ∀ i j, G.Adj i j →
      Nat.Coprime (2 * (g i).val + 1) (2 * (g j).val + 1) := by
  obtain ⟨e, he⟩ := finite_upset_counts_match (odd_label_anchors a)
    (fun i : Fin n => (i.val+1).primeFactors) hc
  exact odd_prime_of_anchor_perm a ha e he G h
