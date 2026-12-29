import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyReserveLocalGains
import AFTD.Kb.GameTheoryEconomics.MonotoneGoodsOneDollarSubsidyCommonIncrements
import AFTD.Kb.GameTheoryEconomics.SubsidyOfFixedRowDeletions
import AFTD.Kb.GameTheoryEconomics.IsEnvyFreeWithSubsidy
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# monotone_goods_one_dollar_subsidy_local_gains

Topic: fair_division   Node: b527b58359ea

Provenance: original. Related work: OP-4525, IN-3336. Section 6 of arXiv:2612.40813 asks for one dollar for arbitrary monotone valuations with unit marginal bound after proving a logarithmic subsidy. The earlier AFTD result monotone_goods_one_dollar_subsidy_common_increments requires equal marginal values across the known agents for each special placement. Here local assignment gains replace those equalities. See experiments 90602 and 90606 for the separation and state/campaigns/subsidy3336/GAINS.md.

Given n agents with arbitrary real valuations on subsets of m goods, take n base bundles B and a family E indexed by the n labels. Let D and S be disjoint subsets of n labels, with D nonempty. Put h=n−|D|−|S| and assume |D|·h ≤ |S|+h+1. Choose one exceptional agent z. Use the extras E(j) at indices in D∪S only. The bases and used extras together cover the goods, and distinct bases, distinct used extras, and every base and used extra are disjoint. At label c the base is B(c) and extension by j means B(c)∪E(j). For each i other than z the base scores have spread at most one, all extended scores over j in D∪S and all destinations together have spread at most one, and every extension increases its corresponding base score by an amount between zero and one. For each j in S, each label c and every h-element set H of labels other than c, assume some real d ≤ 1 satisfies the following two tests. Use any permutation r assigning labels to agents. First, for each a in H, use the set K={c}∪(H minus a) and require z outside r(K). With c extended by j and the other labels in K at their base values, the total on K is at most d plus the total using only bases on K after some reassignment of its agents. Second, take K={c}∪H, again with z outside r(K). Given only base values, there is a reassignment on K with c extended by j that raises the total by at least d. Each test quantifies over all r meeting its exclusion, with the reassignment fixing every label outside K. Then there exists a complete allocation with envy-free subsidies between zero and one inclusive for every agent.
-/

theorem monotone_goods_one_dollar_subsidy_local_gains {m n : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (z : Fin n)
    (D S : Finset (Fin n)) (hD : D.Nonempty) (hDS : Disjoint D S)
    (hd : D.card * (Dᶜ.card - S.card) ≤ Dᶜ.card + 1)
    (B E : Fin n → Finset (Fin m))
    (hb : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (he : ∀ j ∈ D ∪ S, ∀ k ∈ D ∪ S, j ≠ k → Disjoint (E j) (E k))
    (hbe : ∀ a, ∀ j ∈ D ∪ S, Disjoint (B a) (E j))
    (hall : ∀ g, (∃ a, g ∈ B a) ∨ (∃ j ∈ D ∪ S, g ∈ E j))
    (hx : ∀ i, i ≠ z → ∀ a b, v i (B a) ≤ v i (B b) + 1)
    (hy : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ k ∈ D ∪ S, ∀ a b,
      v i (B a ∪ E j) ≤ v i (B b ∪ E k) + 1)
    (hg : ∀ i, i ≠ z → ∀ j ∈ D ∪ S, ∀ a,
      v i (B a) ≤ v i (B a ∪ E j) ∧ v i (B a ∪ E j) ≤ v i (B a) + 1)
    (hs : ∀ j ∈ S, ∀ (c : Fin n) (H : Finset (Fin n)), c ∉ H →
      H.card = (D ∪ S)ᶜ.card →
      ∃ d : ℝ, d ≤ 1 ∧
        (∀ a ∈ H, ∀ r : Equiv.Perm (Fin n), (∀ k ∈ insert c (H.erase a), r k ≠ z) →
          ∃ t : Equiv.Perm (Fin n), (∀ k ∉ insert c (H.erase a), t k = r k) ∧
            v (r c) (B c ∪ E j) + (∑ k ∈ H.erase a, v (r k) (B k)) ≤
              v (t c) (B c) + (∑ k ∈ H.erase a, v (t k) (B k)) + d) ∧
        (∀ r : Equiv.Perm (Fin n), (∀ k ∈ insert c H, r k ≠ z) →
          ∃ t : Equiv.Perm (Fin n), (∀ k ∉ insert c H, t k = r k) ∧
            v (r c) (B c) + (∑ k ∈ H, v (r k) (B k)) ≤
              v (t c) (B c ∪ E j) + (∑ k ∈ H, v (t k) (B k)) - d)) :
    ∃ (τ : Fin m → Fin n) (p : Fin n → ℝ),
      is_envy_free_with_subsidy v τ p ∧ ∀ i, p i ≤ 1 := by
  classical
  obtain ⟨p,hp⟩ := subsidy_reserve_local_gains z D S hD hDS hd
    (fun i a => v i (B a)) (fun i j a => v i (B a ∪ E j)) hx hy hg hs
  obtain ⟨σ,hσ⟩ := SubsidyPack.arrangement (D ∪ S) B E hb he hbe hall p
  apply subsidy_of_fixed_row_deletions v σ z 1
  intro a b π hπ
  obtain ⟨ρ,hρ,hle⟩ := hp a b π hπ
  refine ⟨ρ,hρ,?_⟩
  simpa only [hσ,SubsidyPack.bundle,apply_ite (v _)] using hle
