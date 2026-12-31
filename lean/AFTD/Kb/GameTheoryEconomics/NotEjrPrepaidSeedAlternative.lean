import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidOfSeedAlternative
import AFTD.Kb.GameTheoryEconomics.EjrVariantGridObstruction
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue

/-!
# not_ejr_prepaid_seed_alternative

Topic: social_choice   Node: 35fd593f6c6d

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

The following universal claim fails. For the prepaid test let seed D lie in a subset S of the n voters. Every demand lies in S, has mass at least 1+1/t and contains at least w/n seed mass. Each voter has mass a/n, n and a are positive, t≥4, and w is a positive integer with tw≤n. There is a choice of promotions, prices and a list satisfying the prepaid test with surplus at least w/n, or there is such a choice allowing a deficit of (t−1)/t but requiring seed mass strictly less than w/n to remain below t+1 hits. All other endpoint, promotion, price and witness constraints are unchanged.
-/

theorem not_ejr_prepaid_seed_alternative :
  ¬ (∀ (n a t w : ℕ), 0<n → 0<a → 4≤t → 0<w → t*w ≤ n →
    ∀ (S D : Finset (Fin n)) (F : Finset (Finset (Fin n))), D ⊆ S →
      (∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a)) →
      (∀ G ∈ F, w ≤ (G ∩ D).card*a) → EJRFork.choice S D F a t w) := by
  intro solve
  obtain ⟨q,hq,S,D,F,ds,ok,bad⟩ := ejr_variant_grid_obstruction
  apply bad
  apply solve _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) _ _ _ ds
  · intro G f
    obtain ⟨s,b,_⟩ := ok G f
    exact ⟨s,by omega⟩
  intro G f
  have := (ok G f).2.2
  omega
