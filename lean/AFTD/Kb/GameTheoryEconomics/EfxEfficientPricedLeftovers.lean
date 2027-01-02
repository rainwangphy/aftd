import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxMaximalBonusMatching
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxEfficientSpareMatching
import AFTD.Kb.GameTheoryEconomics.EfxEnvyFreeParetoRound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_efficient_priced_leftovers

Topic: fair_division   Node: a0024c15858b

Provenance: helper lemma. OP-7, IN-4034. Steps 72, 80–84 and efx_efficient_spare_matching. Fixed extensions in arXiv:2503.01368 §5, charity in arXiv:2102.10654 §4, price comparisons in https://hexagonmath.org/pdf/2612.00534v1#page=13 and https://hexagonmath.org/pdf/2612.11073v1#page=3. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiments 103132 and 103137.

Take nonnegative additive utilities and disjoint partial EFX efficient for the multiset of sizes. Suppose each of the s unassigned goods in U covers every envy gap and s is at most the agent count n. Let k be positive and bound the size of an ordinary envy matching. There is an EFX extension giving at most one good from U to each agent while leaving at most the minimum of k−1 and n−s−2 goods of U, with truncated subtraction.
-/

set_option maxHeartbeats 1400000
namespace EfxRelay
open Finset EfxTwin EfxOffer EfxTickets
variable {m n k : ℕ} {u : Fin n → Fin m → ℝ} {X B : Fin n → Bag m} {U : Bag m}

lemma leftCount (r : Fits u X U B) :
    (EmptySeats B).card + U.card = n + (Leftover U B).card := by
  classical
  have sub : univ.biUnion B ⊆ U := by
    intro g hg
    obtain ⟨i,_,gi⟩ := mem_biUnion.mp hg
    exact r.2.1 _ gi
  have eq : Leftover U B = U \ univ.biUnion B := by
    ext g
    simp [Leftover]
  have tall : (EmptySeats B).card + (univ.biUnion B).card = n := by
    rw [card_biUnion (by exact fun i _ j _ ne => r.1 i j ne)]
    unfold EmptySeats
    rw [card_eq_sum_ones, sum_filter,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, 1 := by
        refine sum_congr rfl (fun i _ => ?_)
        by_cases e : B i = ∅
        · simp [e]
        rw [if_neg e]
        have a := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        have b := r.2.2.1 i
        omega
      _ = n := by simp
  rw [eq,card_sdiff_of_subset sub]
  have l := card_le_card sub
  omega

end EfxRelay
open Finset EfxTwin EfxOffer EfxRound EfxTickets EfxRelay

theorem efx_efficient_priced_leftovers {n m k : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (X : Fin n → Bag m) (U : Bag m)
    (dis : is_partial_allocation X) (fair : ∀ i j, i ≠ j → Pass (u i) (X i) (X j))
    (free : ∀ i, Disjoint U (X i)) (opt : FullEff u X univ)
    (prices : Covers u X U) (num : U.card ≤ n)
    (pos : 0 < k) (cap : Capped u X univ k) :
    ∃ B : Fin n → Bag m, Fits u X U B ∧
      (Leftover U B).card ≤ min (k - 1) (n - U.card - 2) := by
  classical
  let D := univ.filter (Fits u X U)
  have init : (fun _ => ∅) ∈ D := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa [Fits,is_partial_allocation] using fair
  obtain ⟨B,bm,top⟩ := D.exists_max_image (fun Z => ∑ i, merit u Z i) ⟨_,init⟩
  have r := (mem_filter.mp bm).2
  have mx : EfxRelay.Maximal u X U B :=
    fun C t _ => top C (mem_filter.mpr ⟨mem_univ _,t⟩)
  refine ⟨B,r,?_⟩
  by_cases z : (Leftover U B).card = 0
  · rw [z]; exact Nat.zero_le _
  have count := EfxRelay.leftCount r
  have ne : (EmptySeats B).Nonempty := card_pos.mp (by omega)
  have cp : Capped u X (EmptySeats B) k := by
    intro E _ yes sep
    exact cap E (fun _ _ => ⟨mem_univ _,mem_univ _⟩) yes sep
  have a := efx_maximal_bonus_matching u hu X U dis fair free opt prices B r mx ne pos cp
  have bound : Capped u X (EmptySeats B) (max 1 ((EmptySeats B).card / 2)) := by
    intro E sub yes sep
    exact (EfxTickets.half _ _ _ E sub yes sep).trans (le_max_right _ _)
  have b := efx_maximal_bonus_matching u hu X U dis fair free opt prices B r mx ne
    (by omega) bound
  omega
