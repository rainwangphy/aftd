import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfClosedMenu
import AFTD.Kb.GameTheoryEconomics.JointEpistemicMenuIff
import AFTD.Kb.GameTheoryEconomics.EfxPartitionOfSeparateJumps
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# joint_epistemic_menu_of_no_jump

Topic: fair_division   Node: 8b5483a1d877

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Positive case of the menu criterion.

If every agent except r has no possible strict improvement by substitution in the sense of JointEFX.Jump on any good and bundle, there is a nonempty deletion-closed menu valid without knowing r’s valuation. In particular this allows any mixture of unit-demand and binary-valued monotone rows among the known agents.
-/

theorem joint_epistemic_menu_of_no_jump {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) (r : Fin n)
    (quiet : ∀ i, i ≠ r → ∀ g A, ¬JointEFX.Jump (v i) g A) :
    ∃ C, EpistemicMenu.Closed v r C := by
  classical
  refine (joint_epistemic_menu_iff v r).mpr ?_
  intro u hu _
  let w (i : Fin n) := if i = r then u else v i
  have wr : w r = u := if_pos rfl
  have wo (i : Fin n) (hi : i ≠ r) : w i = v i := if_neg hi
  have mono (i) : is_monotone_valuation (w i) := by
    by_cases hi : i = r
    · subst i; rwa [wr]
    · rw [wo i hi]; exact hv i
  have sep : ∀ (g : Fin m) (i j : Fin n), i ≠ j → ∀ (A B : Finset (Fin m)), Disjoint A B →
        JointEFX.Jump (w i) g A → ¬JointEFX.Jump (w j) g B := by
    intro g i j ne A B _ hi hj
    by_cases e : i = r
    · subst i
      rw [wo j ne.symm] at hj
      exact quiet j ne.symm g B hj
    · rw [wo i e] at hi
      exact quiet i e g A hi
  obtain ⟨X,dis,full,efx⟩ := efx_partition_of_separate_jumps (Nat.zero_le _ |>.trans_lt r.isLt)
    w mono sep
  obtain ⟨σ,hs⟩ := EpistemicBridge.realize X dis full
  have fair (i j) (ne : i ≠ j) (g) (hg : g ∈ bundle_of σ j) :
      w i ((bundle_of σ j).erase g) ≤ w i (bundle_of σ i) := by
    rw [hs j] at hg
    rw [hs i,hs j]
    exact efx i j ne g hg
  have known (i) (hi : i ≠ r) (j) (ne : i ≠ j) (g) (hg : g ∈ bundle_of σ j) :
      v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i) := by
    rw [← wo _ hi]
    exact fair i j ne g hg
  refine ⟨σ, ⟨fun i hi => EpistemicBridge.forward v σ i (known i hi),
    ⟨σ,rfl,fun i hi => known i hi r hi⟩,
    fun i _ => ⟨σ,rfl,rfl,fun j hj => known j hj i⟩⟩, ?_⟩
  intro j ne g hg
  rw [← wr]
  exact fair r j ne.symm g hg
