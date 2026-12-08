import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanShallowSaturationIffSharpBlocks
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanExtendedSharpBlock
import AFTD.Kb.Tcs.RecamanShallowWitnessTargets

/-!
# recaman_three_tenths_shallow_density_attained

Topic: combinatorics   Node: d57138cab484

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5, 7 and 9. The finite sign-walk and area witness are from the paper. These structural statements concern the internal matching route.

For every nonnegative integer k there is a finite walk of length ten times k with exactly three times k shallow witnessed rises.
-/

namespace RecamanShallowCopies

def ten (k : Nat) := (List.replicate k (some true)).flatMap recaman_extended_sharp_block

theorem ten_stats (k : Nat) : (ten k).length=10*k ∧ (ten k).count false=3*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [ten,List.replicate_succ,List.flatMap_cons,List.length_append,List.count_append] at ih ⊢
    change (10+_) = _ ∧ (3+_) = _
    omega

theorem ten_shallow (k : Nat) :
    (recaman_shallow_witness_targets (RecamanSharp.path (ten k))).card=3*k := by
  have h := (recaman_shallow_saturation_iff_sharp_blocks (ten k)).2 ⟨_,rfl⟩
  exact h.trans ((RecamanSharp.down_card (ten k)).trans (ten_stats k).2)

end RecamanShallowCopies

theorem recaman_three_tenths_shallow_density_attained (k : Nat) :
    ∃ (N : Nat) (u : Fin (N+1) → ℤ), N=10*k ∧ finite_walk N u ∧
      (recaman_shallow_witness_targets u).card=3*k := by
  let w:=RecamanShallowCopies.ten k
  exact ⟨w.length,RecamanSharp.path w,(RecamanShallowCopies.ten_stats k).1,
    RecamanEquality.word_walk w,RecamanShallowCopies.ten_shallow k⟩
