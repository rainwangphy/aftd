import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedFillLocal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidSpareGlue

/-!
# ejr_seed_full_prices

Topic: social_choice   Node: 5d86ae1b13c7

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. A sufficient condition for ejr_prepaid_schemes_exist based on a choice between extra revenue and saturating seeds in a disjoint family. Motivation from the balanced grid and experiments 94942 and 94948.

If all fresh voters in a demand have t purchases and the seed discount costs at most one t-th of a quota in aggregate, the fee constraint holds.
-/

open EJRPrepaid EJRThree EJRFork Finset

theorem ejr_seed_full_prices {n t a k d : ℕ} {D G : Finset (Fin n)} {L : Blocks n}
    (ht : 4 ≤ t) (bd : t*d ≤ n) (dk : d ≤ k) (sp : (spare D L t).card*a ≤ k)
    (hg : (t+1)*n ≤ G.card*(t*a))
    (full : ∀ i ∈ G, i ∉ D → deg L i = t) :
    t*k*n ≤ (∑ i ∈ G, fees D L t k d i)*a := by
  have eq : (∑ i ∈ G, fees D L t k d i) + (t*d)*(G ∩ spare D L t).card =
      G.card*(t*k) := by
    have e : (∑ i ∈ G, jr (spare D L t) i) = (G ∩ spare D L t).card := by
      unfold jr
      rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
    rw [← e,mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _i ∈ G, t*k := by
        apply sum_congr rfl
        intro i g
        have u : i ∈ D ∨ deg L i = t := or_iff_not_imp_left.mpr (full i g)
        by_cases n : i ∈ spare D L t
        · simp [fees,jr,n,Nat.sub_add_cancel (Nat.mul_le_mul_left t dk)]
        simp [fees,jr,n,u]
      _ = _ := by rw [sum_const,smul_eq_mul]
  have lo := (Nat.mul_le_mul_right a (card_le_card (show G ∩ spare D L t ⊆ spare D L t from
    inter_subset_right))).trans sp
  have z := Nat.mul_le_mul bd lo
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
  linarith only [Nat.mul_le_mul_left (t*k) hg,Nat.mul_le_mul_left t z,congrArg (fun b => t*b*a) eq]
