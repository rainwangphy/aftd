import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeMajorityWins
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# subadditive_half_mms_three_majority_types

Topic: fair_division   Node: 0c0f76eab84d

Provenance: original. Related work: Partial result for OP-4106 in arXiv:2612.31277 §4. Theorem 2 of arXiv:2502.05141 covers two types. Here three types are allowed with one type accounting for at least half the population.

For all positive natural numbers a,b, natural c with a+b ≤ c, any natural m and any three real-valued valuations v indexed by Fin 3 on subsets of Fin m, each zero on the empty set, monotone and subadditive, take a type map T from Fin (a+b+c) to Fin 3. Suppose List.ofFn T has counts a,b,c of 0,1,2 respectively. There exists an allocation σ from Fin m to Fin (a+b+c) giving each i value at least half of maximin_share (v (T i)) (a+b+c) under v (T i).
-/

theorem subadditive_half_mms_three_majority_types {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a+b ≤ c)
    (m : ℕ) (v : Fin 3 → Finset (Fin m) → ℝ) (T : Fin (a+b+c) → Fin 3)
    (ht : (List.ofFn T).count 0 = a ∧ (List.ofFn T).count 1 = b ∧ (List.ofFn T).count 2 = c)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S S', v i (S ∪ S') ≤ v i S + v i S') :
    ∃ σ : Fin m → Fin (a+b+c), ∀ i,
      (1 / 2 : ℝ) * maximin_share (v (T i)) (a+b+c) ≤ v (T i) (bundle_of σ i) := by
  obtain ⟨C,h⟩ := mms_share_blocks (d := a+b+c) (by omega) v (fun i => (hv i).2.2)
  have perm : List.Perm (List.replicate a (0 : Fin 3) ++ List.replicate b 1 ++ List.replicate c 2)
      (List.ofFn T) := by
    rw [List.perm_iff_count]
    intro i
    fin_cases i <;> simp [List.count_replicate,ht.1,ht.2.1,ht.2.2]
  have pp := perm.map (fun i => (i,false))
  simp only [List.map_append,List.map_replicate,List.map_ofFn,Function.comp_def] at pp
  have z := mms_three_majority_wins h 0 1 2
    (fun X Y hxy hw => hw.trans ((hv 2).2.1.2 _ _ hxy)) ha hb hc rfl
  obtain ⟨σ,hs⟩ := mms_slots_to_allocation (T := T) (by omega) (mms_pack_slots_perm pp z)
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨S,hi,he⟩ := hs i
  exact he.trans ((hv (T i)).2.1.2 _ _ hi)
