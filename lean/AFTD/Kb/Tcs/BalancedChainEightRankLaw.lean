import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainMixtureLaw
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_eight_rank_law

Topic: combinatorics   Node: 1ac408ba8bde

Provenance: helper lemma. OP-4444, the gap in size in §7 of arXiv:2612.39219. Toward balanced_chain_quadratic by giving thin families too few chances to pass separated rank tests. See experiment 84115 for a three-block version of the probability calculation.

Fix natural C and q. There is a positive constant K such that on every sufficiently large even number n of labels, for every family of at most C n² subsets and every target half-set Y, there is a probability law on half-sets Z with these properties. Every family member with discrepancy at most one for any Z in the support has discrepancy at most n/q for Y (no restriction for q zero). For every positive integer s and any sequence of h increasing family members (1≤h≤8) of even size separated from one another and from the two endpoints in cardinality by at least n/s, suppose each has at least n²/s^16 family members within symmetric difference n/(10^9 s). The probability of exactly bisecting all h members by Z is at most K s^96/n^h.
-/

open Finset in
theorem balanced_chain_eight_rank_law (C q : ℕ) :
    ∃ K N : ℕ, 0 < K ∧ ∀ d ≥ N, 0 < d →
      ∀ F : Finset (Finset (Fin (2*d))), F.card ≤ C*(2*d)^2 →
      ∀ Y : Finset (Fin (2*d)), Y.card = d →
      ∃ μ : Finset (Fin (2*d)) → ℝ, (∀ Z, 0 ≤ μ Z) ∧ (∑ Z, μ Z) = 1 ∧
        (∀ Z, 0 < μ Z → Z.card = d ∧
          ∀ X ∈ F, X.card ≤ 2*(X ∩ Z).card + 1 → 2*(X ∩ Z).card ≤ X.card + 1 →
            q*X.card ≤ 2*q*(X ∩ Y).card + 2*d ∧ 2*q*(X ∩ Y).card ≤ q*X.card + 2*d) ∧
        ∀ s : ℕ, 0 < s →
          ∀ h : ℕ, 1 ≤ h → h ≤ 8 →
          ∀ A : Fin h → Finset (Fin (2*d)), Monotone A →
          (∀ j, A j ∈ F ∧ (A j).card % 2 = 0 ∧
            2*d ≤ s*(A j).card ∧ 2*d ≤ s*(2*d-(A j).card) ∧
            (2*d)^2 ≤ s^16 * (F.filter (fun B =>
              1000000000*s*((B \ A j).card + (A j \ B).card) ≤ 2*d)).card) →
          (∀ j k, j < k → 2*d ≤ s*((A k).card - (A j).card)) →
          ((2*d : ℕ) : ℝ)^h *
            (∑ Z ∈ univ.filter (fun Z : Finset (Fin (2*d)) =>
              ∀ j, 2*(A j ∩ Z).card = (A j).card), μ Z) ≤ (K : ℝ) * (s : ℝ)^96 := by
  obtain ⟨K,L,N,kp,_,law⟩ := balanced_chain_mixture_law C q
  refine ⟨K,N,kp,?_⟩
  intro d dn hd F size Y hy
  obtain ⟨μ,nn,total,supp,_,bound⟩ := law d dn hd F size Y hy
  exact ⟨μ,nn,total,supp,bound⟩
