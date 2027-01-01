import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# epistemic_actual_exchange_obstruction

Topic: fair_division   Node: 9e5208c94974

Provenance: original. Related work: OP-4721, IN-3774. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Failure of the exchange in epistemic_reservation_exchange if both remaining agents must be actually EFX. Experiments 100090 and 100096.

On four goods take b,c to be indicators of containing goods 2 and 1, respectively. There exist a partition X,B,C and a good g in B such that b accepts B and c accepts C. Among all partitions Y,P,Q with b accepting P and c accepting Q, none strictly enlarges X to Y, and none has Y containing B with g removed. Covering another bundle means weakly preferring the held bundle to every one-good deletion of that bundle. Accepting means covering both other bundles in the partition.
-/

namespace TwoActual
open EpistemicTriple Finset

noncomputable def token (g : Fin 4) (S : Bag 4) : ℝ := if g ∈ S then 1 else 0

lemma mono (g : Fin 4) : is_monotone_valuation (token g) := by
  refine ⟨by simp [token],?_⟩
  intro S T h
  unfold token
  by_cases u : g ∈ S
  · rw [if_pos u,if_pos (h u)]
  rw [if_neg u]
  split <;> norm_num

lemma single {X H : Bag 4} {g : Fin 4} (s : Safe (token g) H X) (ng : g ∉ H)
    (hx : g ∈ X) : X = {g} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
  intro y hy
  apply mem_singleton.mpr
  by_contra h
  have u := s y hy
  norm_num [token,ng,hx,Ne.symm h] at u

end TwoActual
open EpistemicTriple TwoActual Finset

theorem epistemic_actual_exchange_obstruction :
    ∃ (b c : Row 4) (X B C : Bag 4) (g : Fin 4),
      is_monotone_valuation b ∧ is_monotone_valuation c ∧
      (∀ T, b T = if (2 : Fin 4) ∈ T then 1 else 0) ∧
      (∀ T, c T = if (1 : Fin 4) ∈ T then 1 else 0) ∧
      Split X B C ∧ Seat b B X C ∧ Seat c C X B ∧ g ∈ B ∧
      ∀ Y P Q, Split Y P Q → Seat b P Y Q → Seat c Q Y P →
        (X ⊆ Y → X = Y) ∧ ¬ B.erase g ⊆ Y := by
  refine ⟨token 2,token 1,{1},{0,2,3},∅,0,mono 2,mono 1,fun _ => rfl,fun _ => rfl,
    ?_,?_,?_,by decide,?_⟩
  · unfold Split
    decide +kernel
  · simp [Seat,Safe,token]
  · constructor
    · simp [Safe,token]
    intro h _
    simp [token]
  intro Y P Q d p q
  constructor
  · intro u
    have t : (1 : Fin 4) ∈ Y := u (by decide)
    exact (single q.1 ((d _).2.2.1 t) t).symm
  · intro u
    have t : (2 : Fin 4) ∈ Y := u (by decide)
    have w : (3 : Fin 4) ∈ Y := u (by decide)
    rw [single p.1 ((d _).2.1 t) t] at w
    exact (by decide : (3 : Fin 4) ∉ ({2} : Bag 4)) w
