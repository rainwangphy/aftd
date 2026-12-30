import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FiniteOneExceptionAssignment
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsAllPairs
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationBundleLastCases
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_insert_except_one

Topic: fair_division   Node: b0564e85a83d

Provenance: helper lemma. OP-7, conditions for a minimal counterexample. Compare the earlier two-good permutation argument for a universal bottom pair and https://hexagonmath.org/2612.11073v1 for the four-good universal boundary. The four-agent free observer guarantee is reported in https://github.com/Nara3544/efx-four-agents-ten-goods/tree/23d62ec14b24c944cd5ac5bab038f9ee4cdbd84b/bottom-layer .

Append one nonnegative good to an EFX allocation of nonnegative additive goods. If every agent except one values the new good at most as highly as every old good, then a permutation of the old bundles and placement of the new good preserves EFX and all initial utilities. Even before any deletion, the exceptional agent does not envy the recipient.
-/

set_option maxHeartbeats 600000

theorem efx_insert_except_one {m n : ℕ} (u : Fin n → Fin (m+1) → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (e : Fin n)
    (hm : ∀ i, i ≠ e → ∀ g : Fin m, u i (Fin.last m) ≤ u i g.castSucc)
    (σ : Fin m → Fin n) (hs : is_efx_goods (fun i g => u i g.castSucc) σ) :
    ∃ (p : Equiv.Perm (Fin n)) (s : Fin n),
      let τ := Fin.lastCases s (fun g => p.symm (σ g))
      is_efx_goods u τ ∧
      (∀ i, additive_valuation (fun g : Fin m => u i g.castSucc) (bundle_of σ i) ≤
        additive_valuation (u i) (bundle_of τ i)) ∧
      (s ≠ e → additive_valuation (u e) (bundle_of τ s) ≤
        additive_valuation (u e) (bundle_of τ e)) := by
  let w (i j : Fin n) := additive_valuation (fun g : Fin m => u i g.castSucc) (bundle_of σ j)
  obtain ⟨p,s,ir,ordinary,exc⟩ := finite_one_exception_assignment w e (u e (Fin.last m)) (hu e _)
  let ρ := fun g => p.symm (σ g)
  let τ : Fin (m+1) → Fin n := Fin.lastCases s ρ
  have val (i j) : additive_valuation (u i) (bundle_of τ j) =
      w i (p j) + if s = j then u i (Fin.last m) else 0 := by
    unfold τ ρ
    rw [additive_valuation_bundle_last_cases,bundle_of_permute_agents]
  have better (i) : w i i ≤ additive_valuation (u i) (bundle_of τ i) := by
    rw [val]
    apply (ir i).trans
    by_cases hi : i = e
    · subst i; simp
    simp only [hi,and_false,if_false,add_zero]
    split <;> simp [hu i _]
  have envy (h : s ≠ e) : additive_valuation (u e) (bundle_of τ s) ≤
      additive_valuation (u e) (bundle_of τ e) := by
    rw [val,val,if_pos rfl,if_neg h,add_zero]
    exact exc (Ne.symm h)
  refine ⟨p,s,?_,better,envy⟩
  change is_efx_goods u τ
  intro i j hij g hg
  by_cases hj : j = s
  · subst j
    rw [additive_valuation_erase_of_mem _ _ _ hg]
    by_cases hi : i = e
    · subst i; exact (sub_le_self _ (hu _ _)).trans (envy (Ne.symm hij))
    rw [val,val,if_pos rfl,if_neg (Ne.symm hij),add_zero]
    have le : u i (Fin.last m) ≤ u i g := by
      rcases Fin.eq_castSucc_or_eq_last g with ⟨a,rfl⟩|rfl
      · exact hm i hi a
      exact le_rfl
    linarith [ordinary i hij]
  · have mem : τ g = j := by simpa [bundle_of] using hg
    rcases Fin.eq_castSucc_or_eq_last g with ⟨a,rfl⟩|rfl
    · have ha : a ∈ bundle_of σ (p j) := by
        simpa [bundle_of,τ,ρ,Equiv.symm_apply_eq] using mem
      have le := is_efx_goods_all_pairs (fun i g => u i g.castSucc)
        (fun i g => hu i _) σ hs i (p j) a ha
      rw [additive_valuation_erase_of_mem _ _ _ ha] at le
      rw [additive_valuation_erase_of_mem _ _ _ hg,val,if_neg (Ne.symm hj),add_zero]
      exact le.trans (better i)
    exact (hj (by simpa [τ] using mem.symm)).elim
