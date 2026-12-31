import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparePathGains
import AFTD.Kb.GameTheoryEconomics.EfxTerminalPairOptions
import AFTD.Kb.GameTheoryEconomics.EfxTerminalSeed
import AFTD.Kb.GameTheoryEconomics.EfxTerminalExtension
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxFailedCompletionFreePair
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_terminal_simultaneous_gains

Topic: fair_division   Node: 055eddb82812

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N38 of the conditions graph. Simultaneous gains on the terminal partition in sources.md. Adapt the proof of efx_spares_bounded_by_unenvied_outsiders.

On one terminal partition with the common pair for every omitted insider, every regular passes all deletion tests and weakly improves. At least as many outsiders as there were unused goods in the original positive legal best table strictly improve.
-/

open Finset EfxReach EfxSparePath EfxTerminal
open scoped Classical

theorem efx_terminal_simultaneous_gains {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) (opt : EfxReach.best u f e X)
    (pos : (EfxReach.spare X).Nonempty) :
    ∃ (σ : Fin m → Fin n) (b : Fin n), EfxTerminal.Terminal u f e X σ ∧
      EfxTerminal.Options u f e X σ b ∧
      (∀ i, i ≠ e → efx_seated u σ i ∧
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) ∧
      (EfxReach.spare X).card ≤ (Finset.univ.filter fun i => i ∉ EfxReach.group u f X e ∧
        additive_valuation (u i) (X i) < additive_valuation (u i) (bundle_of σ i)).card := by
  classical
  obtain ⟨Y,a,hd,⟨g,hg⟩,ye,inc,rest,count⟩ := efx_spare_path_gains u hu f e X hx opt pos
  have he := inside u f X e
  have ae : a ≠ e := fun eq => inc.1 (eq.symm ▸ he)
  obtain ⟨τ,sub,old⟩ := EfxFlow.begin_seating e Y hd
  have ge (i) (ne : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of τ i) := by
    rw [old i ne]
    rcases rest i ne with h|h
    · rw [h]
    exact h.2.2.2.le
  have test (i) (ie : i ≠ e) (j) (je : j ≠ e) (x) (mem : x ∈ bundle_of τ j) :
      additive_valuation (u i) ((bundle_of τ j).erase x) ≤ additive_valuation (u i) (X i) := by
    rw [old j je] at mem ⊢
    rcases rest j je with h|h
    · rw [h] at mem ⊢
      exact (hx.2.1 i ie).2 j (mem_univ _) x mem
    exact h.2.1 i ie x mem
  have extra : g ∈ bundle_of τ e := by
    by_cases eq : τ g = e
    · exact mem_filter.mpr ⟨mem_univ _,eq⟩
    have mem : g ∈ bundle_of τ (τ g) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [old _ eq] at mem
    exact ((mem_filter.mp hg).2 _ mem).elim
  have grow : additive_valuation (u a) (X a) < additive_valuation (u a) (bundle_of τ e) := by
    rw [← ye]
    exact sum_lt_sum_of_subset sub extra ((mem_filter.mp hg).2 e) (hu a g) (fun x _ _ => (hu a x).le)
  have seed : Seed u f e X τ := by
    refine ⟨⟨fun i ne => ⟨ge i ne,fun j je x mem => (test i ne j je x mem).trans (ge i ne)⟩,
      ?_,?_⟩,a,ae,?_,grow,fun j je x mem => lt_of_le_of_lt (test a ae j je x mem) grow⟩
    · intro i hi ne
      rw [old i ne]
      exact (rest i ne).resolve_right (fun h => h.1 hi)
    · intro i hi
      have ne : i ≠ e := fun eq => hi (eq.symm ▸ he)
      rw [old i ne]
      rcases rest i ne with h|h
      · rw [h];exact old_rej u f e X i hi
      exact h.2.2.1
    · rw [old a ae];exact inc.2.2.2
  obtain ⟨σ,s,weak⟩ := efx_terminal_extension u hu f e X hx opt seed
  obtain ⟨b,hb⟩ := efx_terminal_pair_options u hu f e X hx s
  refine ⟨σ,b,s,hb,?_,count.trans (card_le_card ?_)⟩
  · intro i ie
    refine ⟨fun j _ => ?_,(s.good i ie).1⟩
    by_cases je : j = e
    · subst j;exact s.test i ie
    exact (s.good i ie).2 j je
  intro i hi
  have h := (mem_filter.mp hi).2
  have ne : i ≠ e := fun eq => h.1 (eq.symm ▸ he)
  have up := weak i ne
  rw [old i ne] at up
  exact mem_filter.mpr ⟨mem_univ _,h.1,lt_of_lt_of_le h.2.2.2 up⟩
