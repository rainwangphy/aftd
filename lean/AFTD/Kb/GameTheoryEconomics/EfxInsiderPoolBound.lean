import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTerminalSimultaneousGains
import AFTD.Kb.GameTheoryEconomics.EfxTerminalSeed
import AFTD.Kb.GameTheoryEconomics.EfxTerminalExtension
import AFTD.Kb.GameTheoryEconomics.EfxRejectedPoolSum
import AFTD.Kb.GameTheoryEconomics.EfxZeroThresholdIff
import AFTD.Kb.GameTheoryEconomics.EfxPositiveThresholdAttained
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxTerminalPairOptions
import AFTD.Kb.GameTheoryEconomics.EfxSeated

/-!
# efx_insider_pool_bound

Topic: fair_division   Node: 1ee2dccf35ce

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N30 of the conditions graph in derivations.md. Add the strict rejections from the same terminal partition.

At positive values and zero floors, if a best legal regular table has a spare good, every insider values the entire pool outside the regular insider seats strictly below her deletion threshold times one plus the number of outsiders. The threshold is attained on some regular insider seat.
-/

open Finset EfxReach EfxTerminal

theorem efx_insider_pool_bound {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u (fun _ => 0) e X) (opt : EfxReach.best u (fun _ => 0) e X)
    (pos : (EfxReach.spare X).Nonempty) :
    let S := EfxReach.group u (fun _ => 0) X e
    ∀ i ∈ S,
      additive_valuation (u i) (EfxTerminal.pool S e X) <
        (((Finset.univ \ S).card : ℝ) + 1) * EfxTerminal.threshold u X e i ∧
      ∃ j ∈ S, j ≠ e ∧ ∃ g ∈ X j,
        EfxTerminal.threshold u X e i = additive_valuation (u i) ((X j).erase g) := by
  intro S i hi
  obtain ⟨σ,_,s,_⟩ := efx_terminal_simultaneous_gains u hu _ e X hx opt pos
  have reject (j) (h : j = e ∨ j ∉ S) :
      additive_valuation (u i) (bundle_of σ j) < threshold u X e i := by
    have bad : ¬ EfxSparePath.accepts u (fun _ => 0) X e (bundle_of σ j) := by
      rcases h with rfl|h
      · exact s.stop
      exact s.reject j h
    exact lt_of_not_ge fun ge => bad ⟨i,hi,(efx_zero_threshold_iff u e X i _).mpr ge⟩
  have hp : 0 < threshold u X e i := lt_of_le_of_lt
    (sum_nonneg fun g _ => (hu i g).le) (reject e (Or.inl rfl))
  exact ⟨efx_rejected_pool_sum u e X (bundle_of σ) S (inside u _ X e)
    (EfxTerminal.disj σ) (fun g => ⟨σ g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) s.same i _ reject,
    efx_positive_threshold_attained u (fun i g => (hu i g).le) e X i hi hp⟩
