import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsLinearBidPacking

/-!
# mms_linear_class_packing

Topic: fair_division   Node: 2b8b042d7542

Provenance: original. Related work: OP-4106, IN-2739. A weaker form of the half maximin share question of arXiv:2612.31277, Section 4, with a benchmark of c n bundles. mms_quadratic_class_packing proves d > n(n-1). See state/campaigns/subadditive_half_mms/surplus.md.

There is a natural number c such that the following holds for all natural m, n and d with d positive and c n at most d. Let n agents each have d pairwise disjoint classes of goods from Fin m and a monotone winning predicate on sets of goods, such that for every class of an agent and every set S, the part of the class inside S or the part outside S wins for that agent. Then there are pairwise disjoint sets of goods, one per agent, each winning for its agent.
-/

theorem mms_linear_class_packing :
    ∃ c : ℕ, ∀ (m n d : ℕ), 0 < d → c * n ≤ d →
      ∀ (W : Fin n → Finset (Fin m) → Prop) (C : Fin n → Fin d → Finset (Fin m)),
        (∀ i S T, S ⊆ T → W i S → W i T) → mms_cut_blocks W C →
        ∃ S : Fin n → Finset (Fin m), (∀ i, W i (S i)) ∧
          Pairwise fun i j => Disjoint (S i) (S j) := by
  refine ⟨43,fun m n d _ hd W C mono h => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact ⟨fun _ => ∅,fun i => i.elim0,fun i => i.elim0⟩
  exact mms_linear_bid_packing hn (by omega : 42*n < d) mono h
