import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanDeepResidualMatchingProperty
import AFTD.Kb.Tcs.RecamanShallowAreaAssignment
import AFTD.Kb.Tcs.RecamanShallowAreaPartialMatching
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets
import AFTD.Kb.Tcs.RecamanShortestBandOneHallProperty
import AFTD.Kb.Tcs.RecamanExactAreaCharge
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanLevelArea

/-!
# recaman_deep_residual_implies_band_hall

Topic: combinatorics   Node: b07eab42ec08

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

A band-one matching for the deep targets after reserving the shallow charges implies the full shortest-window band-one Hall condition.
-/

theorem recaman_deep_residual_implies_band_hall (h : recaman_deep_residual_matching_property) :
    recaman_shortest_band_one_hall_property := by
  classical
  intro N _ u h0 hu S sub
  let T := recaman_shallow_witness_targets u
  let f := recaman_shallow_area_assignment u
  let R := finite_walk_witnessed_up_steps u \ T
  obtain ⟨g,gi,good⟩ := h N u h0 hu
  obtain ⟨fi,shallow⟩ := recaman_shallow_area_partial_matching u hu
  let assign (t : Fin N) := if t ∈ T then f t else g t
  let eligible (t j : Fin N) := j < t ∧ |u j.castSucc-u t.castSucc| ≤ (1:ℤ) ∧
    ∀ s, finite_walk_witness u s t → s ≤ j.castSucc
  have inRow (t : Fin N) (ht : t ∈ S) :
      assign t ∈ finite_walk_down_steps u ∧ eligible t (assign t) := by
    by_cases st : t ∈ T
    · have ed := shallow t st
      have band : |u (f t).castSucc-u t.castSucc| ≤ (1:ℤ) := by
        change |u (recaman_shallow_area_assignment u t).castSucc-u t.castSucc| ≤ (1:ℤ)
        rw [ed.2.1, abs_le]
        omega
      simpa only [assign,if_pos st] using
        And.intro ed.1 (And.intro ed.2.2.1 (And.intro band ed.2.2.2.1))
    · have rt : t ∈ R := Finset.mem_sdiff.mpr ⟨sub ht,st⟩
      have ed := good t rt
      simpa only [assign,if_neg st] using And.intro (Finset.mem_sdiff.mp ed.1).1 ed.2
  have different (a b : Fin N) (sa : a ∈ T) (rb : b ∈ R) : f a ≠ g b := by
    intro e
    exact (Finset.mem_sdiff.mp (good b rb).1).2 (Finset.mem_image.mpr ⟨a,sa,e⟩)
  apply Finset.card_le_card_of_injOn assign
  · intro t ht
    obtain ⟨mem,row⟩ := inRow t ht
    exact Finset.mem_filter.mpr ⟨mem,t,ht,row⟩
  · intro a ha b hb eq
    by_cases sa : a ∈ T <;> by_cases sb : b ∈ T
    · exact fi sa sb (by simpa only [assign,if_pos sa,if_pos sb] using eq)
    · exact (different a b sa (Finset.mem_sdiff.mpr ⟨sub hb,sb⟩)
        (by simpa only [assign,if_pos sa,if_neg sb] using eq)).elim
    · exact (different b a sb (Finset.mem_sdiff.mpr ⟨sub ha,sa⟩)
        (by simpa only [assign,if_pos sb,if_neg sa] using eq.symm)).elim
    · exact gi (Finset.mem_sdiff.mpr ⟨sub ha,sa⟩) (Finset.mem_sdiff.mpr ⟨sub hb,sb⟩)
        (by simpa only [assign,if_neg sa,if_neg sb] using eq)
