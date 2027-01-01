import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedIntersectingBlocks
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# joint_epistemic_intersecting_blocks

Topic: fair_division   Node: 76da6b7192ac

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Combine the minimal-support refinement of critical conflicts from arXiv:2604.18216 Section 5 with the directed allocation of reefx_with_one_possible_envy. The other two valuations remain arbitrary.

For three agents with nonnegative monotone real valuations on any finite set of goods, suppose there is a finite family L of pairwise disjoint blocks. Every bundle valued by agent 1 strictly above the empty set attains that value on its intersection with a single block. Within each block any two subsets above the empty-set value for agent 1 intersect. Then there exists a complete allocation simultaneously EEFX at factor one and REEFX, satisfying ordinary EFX on every distinct ordered comparison except possibly that of agent 1 towards agent 0.
-/

open EpistemicTriple EpistemicSupport Finset

theorem joint_epistemic_intersecting_blocks {m : ℕ} (v : Fin 3 → Bag m → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) (L : Finset (Bag m))
    (blocks : ∀ I ∈ L, ∀ J ∈ L, I ≠ J → Disjoint I J)
    (att : ∀ S, v 1 ∅ < v 1 S → ∃ I ∈ L, v 1 (S ∩ I) = v 1 S)
    (hit : ∀ I ∈ L, ∀ X ⊆ I, ∀ Y ⊆ I, v 1 ∅ < v 1 X → v 1 ∅ < v 1 Y → ¬ Disjoint X Y) :
    ∃ σ : Fin m → Fin 3, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ ∧
      ∀ i j : Fin 3, i ≠ j → (i ≠ 1 ∨ j ≠ 0) →
        ∀ g ∈ bundle_of σ j, v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i) := by
  obtain ⟨Q,H,K,P,C,d,x,k,h,f,s,p,w⟩ :=
    epistemic_directed_intersecting_blocks (v 1) (v 2) (v 0) (hv 1) (hv 2) (hv 0) L blocks att hit
  obtain ⟨σ,s0,s1,s2⟩ := realize d
  have fair : ∀ i j : Fin 3, i ≠ j → (i ≠ 1 ∨ j ≠ 0) →
      Safe (v i) (bundle_of σ i) (bundle_of σ j) := by
    intro i j ne notpair
    have a := x.1
    have b := x.2
    have e := k.1
    have f := k.2
    fin_cases i <;> fin_cases j <;> simp [s0,s1,s2] at ne notpair ⊢ <;> assumption
  refine ⟨σ,?_,?_,fair⟩
  · intro i
    by_cases e : i = 1
    · subst i
      rwa [s1]
    exact EpistemicBridge.forward v σ i (fun j ne => fair i j ne (Or.inl e))
  intro r
  by_cases nr : r = 0
  · subst r
    obtain ⟨τ,t0,t1,t2⟩ := realize s
    refine ⟨τ,t0.trans s0.symm,?_⟩
    intro i ne
    rw [s0]
    fin_cases i <;> simp [t1,t2] at ne ⊢
    · exact p
    · exact w
  exact ⟨σ,rfl,fun i hi => fair i r hi (Or.inr nr)⟩
