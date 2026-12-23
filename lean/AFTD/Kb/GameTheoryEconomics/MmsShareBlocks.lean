import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare

/-!
# mms_share_blocks

Topic: fair_division   Node: b7045e3e1ed8

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For positive d, the half-share thresholds of any family of subadditive valuations admit d disjoint cut classes per type.
-/

theorem mms_share_blocks {ι : Type} {m d : ℕ} (hd : 0 < d) (v : ι → Finset (Fin m) → ℝ)
    (hv : ∀ i, ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ C : ι → Fin d → Finset (Fin m),
      mms_cut_blocks (fun i S => (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i S) C := by
  have : Nonempty (Fin m → Fin d) := ⟨fun _ => ⟨0,hd⟩⟩
  have hi (i : ι) : ∃ P : Fin m → Fin d, ∀ j, maximin_share (v i) d ≤ v i (bundle_of P j) := by
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin d => ⨅ j, v i (bundle_of Q j))
    refine ⟨P, fun j => ?_⟩
    unfold maximin_share
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  choose P hp using hi
  refine ⟨fun i j => bundle_of (P i) j, fun i => ⟨?_,?_⟩⟩
  · intro j k hjk
    exact Finset.disjoint_left.mpr fun x hx hy => hjk
      ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  · intro j S
    let B := bundle_of (P i) j
    have hh := hv i (B ∩ S) (B \ S)
    rw [show B ∩ S ∪ (B \ S) = B by ext x; simp; tauto] at hh
    change (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (B ∩ S) ∨
      (1 / 2 : ℝ) * maximin_share (v i) d ≤ v i (B \ S)
    have hle : maximin_share (v i) d ≤ v i B := hp i j
    by_contra! hn
    linarith [hn.1,hn.2]
