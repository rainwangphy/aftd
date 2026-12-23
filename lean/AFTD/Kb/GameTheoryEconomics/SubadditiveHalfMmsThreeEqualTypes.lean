import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsThreeEqualWins
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks

/-!
# subadditive_half_mms_three_equal_types

Topic: fair_division   Node: c433397fc319

Provenance: original. Related work: Partial result for OP-4106 in arXiv:2612.31277 §4. Theorem 2 of arXiv:2502.05141 proves the guarantee with two types in arbitrary proportions. Here three types occur in equal proportions.

For every positive natural k, every natural m, three real-valued valuations v indexed by Fin 3 on subsets of Fin m, each zero on the empty set, monotone and subadditive, and every type map T from Fin (3*k) to Fin 3 with each type occurring exactly k times in List.ofFn T, there exists an allocation σ from Fin m to Fin (3*k) giving each agent i value at least (1/2) times maximin_share (v (T i)) (3*k) under their own valuation.
-/

theorem subadditive_half_mms_three_equal_types {k : ℕ} (hk : 0 < k)
    (m : ℕ) (v : Fin 3 → Finset (Fin m) → ℝ) (T : Fin (3*k) → Fin 3)
    (ht : ∀ j, (List.ofFn T).count j = k)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S S', v i (S ∪ S') ≤ v i S + v i S') :
    ∃ σ : Fin m → Fin (3*k), ∀ i,
      (1 / 2 : ℝ) * maximin_share (v (T i)) (3*k) ≤ v (T i) (bundle_of σ i) := by
  obtain ⟨C,hc⟩ := mms_share_blocks (d := 3*k) (by omega) v (fun i => (hv i).2.2)
  have perm : List.Perm (List.replicate k (0 : Fin 3) ++ List.replicate k 1 ++ List.replicate k 2)
      (List.ofFn T) := by
    rw [List.perm_iff_count]
    intro i
    rw [ht]
    fin_cases i <;> simp [List.count_replicate]
  have pp := perm.map (fun i => (i,false))
  simp only [List.map_append,List.map_replicate,List.map_ofFn,Function.comp_def] at pp
  obtain ⟨σ,hs⟩ := mms_slots_to_allocation (T := T) (by omega)
    (mms_pack_slots_perm pp (mms_three_equal_wins hc 0 1 2))
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨S,hi,he⟩ := hs i
  exact he.trans ((hv (T i)).2.1.2 _ _ hi)
