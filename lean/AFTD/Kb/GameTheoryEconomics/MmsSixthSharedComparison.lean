import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhFirstLayer

/-!
# mms_sixth_shared_comparison

Topic: fair_division   Node: 937e9ac335f1

Provenance: helper lemma. OP-4106, IN-3033. Test of the first allocation for subadditive_one_sixth_mms, using the deletion profile and charge of mms_seventh_first_layer. Extends the separate target test in mms_sixth_offer_mixture_obstruction. See the campaign note on shared trials and experiment 83939.

For a row of classes, its picking tariff profile, prices w and price multiplier c, there is a finite probability law of targets D and sample counts k such that c times the expected product of k and the price of D is at most the total price. For every choice, for each k, of k+1 boards with each good omitted at most once, the mean charge of D intersected with a uniformly selected board, averaged over the law, is at most one. All targets with the same k use the same boards.
-/

def mms_sixth_shared_comparison {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} (W : Finset α → Prop) (C : Finset (Finset α))
    (p : MmsVII.Profile n W C) (w : α → ℝ) (c : ℝ) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℝ) (D : Fin r → Finset α) (k : Fin r → ℕ),
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    c * (∑ i, a i * k i * ∑ x ∈ D i, w x) ≤ ∑ x, w x ∧
    ∀ U : (t : ℕ) → Fin (t+1) → Finset α,
      (∀ t i j, i ≠ j → U t i ∪ U t j = Finset.univ) →
      (∑ i, a i * ((∑ j, MmsVII.charge W C p.q p.p (D i ∩ U (k i) j)) /
        ((k i : ℝ) + 1))) ≤ 1
