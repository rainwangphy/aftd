import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleNineProjectionThreshold
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightClassification
import AFTD.Kb.Tcs.TwoWeaklyCompatibleEightLiftBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitSystemAttainment
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleLiftTreeSound

/-!
# two_weakly_compatible_nine_exact_maximum

Topic: combinatorics   Node: bbbee26ca829

Provenance: original. Related work: OP-3554. Uses the six-label exclusion of arXiv:2612.01710 §2, the projection method in Appendix A, and the AFTD technique note 2026-12-13-op-2807-3. Experiments 92317, 92324, 92368, 92371 and 92378. The upper bound uses a classified projection and keeps the alternatives for singly lifted splits. The lower bound is the existing construction in two_weakly_compatible_split_system_attainment.

Among finite families S of subsets of nine labels that omit label 0 in every member and are 2-weakly compatible, every S has size at most 80 and some such S has size 80. This counts each unordered split once and allows the empty split.
-/

namespace Lift9
open Finset SplitLiftTest SplitTransport
lemma bound (S : Family 9) (norm : ∀ A ∈ S, (0 : Fin 9) ∉ A)
    (ok : split_sides_two_weakly_compatible S) : S.card ≤ 80 := by
  open SplitNineReduce in
    by_contra! big
    obtain ⟨T,t,h,p,c⟩ := complete norm ok big
    have u := both_good h
    obtain ⟨x,sz⟩ := exact_bound t h p c
    obtain ⟨f,hi,l⟩ := arrange _ x u.sym u.ok (fun B b => mem_both.mpr (p B b)) sz
    exact two_weakly_compatible_eight_lift_bound _ (SplitTransport.symm u.sym f) (compat u.ok hi) l
      (by rw [size _ hi,both_size t c])
end Lift9

theorem two_weakly_compatible_nine_exact_maximum :
    (∀ S : Finset (Finset (Fin 9)), (∀ A ∈ S, (0 : Fin 9) ∉ A) →
      split_sides_two_weakly_compatible S → S.card ≤ 80) ∧
    ∃ S : Finset (Finset (Fin 9)), (∀ A ∈ S, (0 : Fin 9) ∉ A) ∧
      split_sides_two_weakly_compatible S ∧ S.card = 80 := by
  exact ⟨Lift9.bound,two_weakly_compatible_split_system_attainment 9 (by decide)⟩
