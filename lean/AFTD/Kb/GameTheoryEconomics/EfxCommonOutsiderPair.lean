import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTerminalSeed
import AFTD.Kb.GameTheoryEconomics.EfxTerminalExtension
import AFTD.Kb.GameTheoryEconomics.EfxTerminalPairOptions
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSeated

/-!
# efx_common_outsider_pair

Topic: fair_division   Node: f264c9b709ec

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N29 of the conditions graph, from the fixed reachable group and the free-pair improvement argument in derivations.md.

For any positive legal best regular table with some unused good, a terminal partition has one outsider who strictly improves on either of two fixed bundles. They are jointly vacant for her and each is a vacancy for every original insider, on the same two slots for all choices of omitted insider.
-/

theorem efx_common_outsider_pair {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) (opt : EfxReach.best u f e X)
    (pos : (EfxReach.spare X).Nonempty) :
    ∃ (σ : Fin m → Fin n) (a : Fin n), EfxTerminal.Terminal u f e X σ ∧
      EfxTerminal.Options u f e X σ a ∧
      a ∉ EfxReach.group u f X e ∧
      additive_valuation (u a) (X a) <
        min (additive_valuation (u a) (bundle_of σ a)) (additive_valuation (u a) (bundle_of σ e)) ∧
      efx_joint_vacancy u a (bundle_of σ a) (bundle_of σ e) ∧
      ∀ b ∈ EfxReach.group u f X e,
        efx_vacancy u b (bundle_of σ a) ∧ efx_vacancy u b (bundle_of σ e) := by
  obtain ⟨τ,start⟩ := efx_terminal_seed u hu f e X hx opt pos
  obtain ⟨σ,s,_⟩ := efx_terminal_extension u hu f e X hx opt start
  obtain ⟨a,h⟩ := efx_terminal_pair_options u hu f e X hx s
  refine ⟨σ,a,s,h,h.1,h.2.1,?_,fun b hb => ?_⟩
  · obtain ⟨ρ,ne,ha,he,rest⟩ := (h.2.2 e (EfxReach.inside u f X e)).2.2
    exact ⟨ρ,e,ne,ha,he,rest⟩
  · obtain ⟨⟨ρ,he,_,seat⟩,ha,_⟩ := h.2.2 b hb
    exact ⟨ha,ρ,he,seat⟩
