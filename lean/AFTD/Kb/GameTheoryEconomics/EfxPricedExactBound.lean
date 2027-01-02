import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEfficientPricedLeftovers
import AFTD.Kb.GameTheoryEconomics.EfxPricedPadding
import AFTD.Kb.GameTheoryEconomics.EfxPricedCyclicLower
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientSpareMatching
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxMaximalBonusMatching

/-!
# efx_priced_exact_bound

Topic: fair_division   Node: 2a030e581415

Provenance: original. Related work: OP-7, IN-4034. Steps 72, 80–84 and efx_efficient_spare_matching. Fixed extensions in arXiv:2503.01368 §5, charity in arXiv:2102.10654 §4, price comparisons in https://hexagonmath.org/pdf/2612.00534v1#page=13 and https://hexagonmath.org/pdf/2612.11073v1#page=3. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103132 and 103137.

For every four natural numbers n,k,s,l with 0 < k and s ≤ n, the inequality min(s,k−1,max(0,n−s−2)) ≤ l holds if and only if the following universal guarantee holds. For every natural m and all nonnegative real additive values u on n agents and m goods, let X be any disjoint partial allocation of bundles with a pool U consisting of all s remaining goods. Assume X satisfies EFX after removing any one good for every pair of distinct agents, and is Pareto efficient among all disjoint partial allocations with the same multiset of bundle cardinalities, including different unassigned sets. Assume each agent’s own value plus the value of any single good from U is at least her value of every old bundle. Assume any set of mutually vertex-disjoint directed envy edges has at most k edges, where i envies j if she values X j strictly above X i. Then there are disjoint bonus sets B i contained in U, each of cardinality at most one, such that for each distinct i,j the value to i of X i union B i covers every one-good deletion from X j union B j, and the number of goods of U belonging to no bonus set is at most l.
-/

set_option maxHeartbeats 1400000
namespace EfxInert
open Finset EfxTwin EfxOffer EfxRound EfxTickets EfxRelay

lemma padTo {n m k s l N : ℕ} (h : Bad n m k s l) (le : n ≤ N) :
    ∃ M, Bad N M k s l := by
  induction N, le using Nat.le_induction with
  | base => exact ⟨m, h⟩
  | succ _ _ ih =>
    obtain ⟨M, hm⟩ := ih
    exact ⟨M + 1 + 1, efx_priced_padding hm⟩

lemma lower {n k s l : ℕ} (miss : l < min s (min (k - 1) (n - s - 2))) :
    ∃ t ≤ k, ∃ m, Bad n m t s (l + 1) := by
  let t := l + 2
  let d := s - (l + 1)
  have ht : 2 ≤ t := by omega
  have size : t + t + d ≤ n := by omega
  have spare : t - 1 + d = s := by omega
  have left : t - 1 = l + 1 := by omega
  obtain ⟨m, h⟩ := padTo (efx_priced_cyclic_lower t d ht) size
  rw [spare, left] at h
  exact ⟨t, by omega, m, h⟩

end EfxInert
open Finset EfxTwin EfxOffer EfxRound EfxTickets EfxRelay

theorem efx_priced_exact_bound (n k s l : ℕ) (pos : 0 < k) (num : s ≤ n) :
    min s (min (k - 1) (n - s - 2)) ≤ l ↔
      ∀ (m : ℕ) (u : Fin n → Fin m → ℝ), (∀ i g, 0 ≤ u i g) →
        ∀ (X : Fin n → Bag m) (U : Bag m), is_partial_allocation X →
          (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) →
          (∀ i, Disjoint U (X i)) → (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) →
          U.card = s → FullEff u X univ → Covers u X U → Capped u X univ k →
          ∃ B : Fin n → Bag m, Fits u X U B ∧ (Leftover U B).card ≤ l := by
  constructor
  · intro bound m u hu X U dis fair free _full count opt prices cap
    obtain ⟨B, fit, small⟩ := efx_efficient_priced_leftovers u hu X U dis fair free
      opt prices (count.le.trans num) pos cap
    have sub : Leftover U B ⊆ U := filter_subset _ _
    rw [count] at small
    exact ⟨B, fit, (le_min ((card_le_card sub).trans count.le) small).trans bound⟩
  intro universal
  by_contra! miss
  obtain ⟨t, tk, m, u, X, U, T, hu, dis, _sizes, free, full, count, fair, opt, prices,
    nt, tails, _envy, forced⟩ := EfxInert.lower miss
  have cap : Capped u X univ k := by
    intro E _ yes sep
    have eq : (E.image Prod.fst).card = E.card := card_image_of_injOn
      (fun e he d hd h => Classical.byContradiction fun ne => (sep e he d hd ne).1 h)
    have sub : E.image Prod.fst ⊆ T :=
      image_subset_iff.mpr fun e he => tails _ _ (yes e he)
    rw [← eq]
    exact (card_le_card sub).trans (nt.trans tk)
  obtain ⟨B, fit, small⟩ := universal m u (fun i g => (hu i g).le) X U dis fair free
    full count opt prices cap
  exact (Nat.not_succ_le_self l) ((forced B fit).1.trans small)
