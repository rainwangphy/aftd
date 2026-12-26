import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnTrace
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_missing_turn_ceiling

Topic: fair_division   Node: 4db7bbb2ed0e

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

With X rejected, no two approvals in B with X, and no division outside X into three bundles reaching X, assume B reaches X. A dearest rejected subset K of B with X detects all subsets of A with Y above X by a strict recut. Each of them is dearer than every rejected subset of B with X.
-/

set_option maxHeartbeats 2000000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering E3130.Joint
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a : Fin 4}
  {A B X Y K S : Goods m}

lemma highestRejected (r : ¬takes u a X) (no : ¬ double u a (B ∪ X)) :
    ∃ K ⊆ B ∪ X, ¬takes u a K ∧ ok (u a) K ((B ∪ X) \ K) ∧
      ∀ D ⊆ B ∪ X, ¬takes u a D → worth (u a) D ≤ worth (u a) K := by
  classical
  let H := B ∪ X
  let V := H.powerset.filter fun D => ¬takes u a D
  have t : X ∈ V := mem_filter.mpr ⟨mem_powerset.mpr subset_union_right,r⟩
  obtain ⟨K,p,k⟩ := exists_max_image V (worth (u a)) ⟨X,t⟩
  obtain ⟨i,nk⟩ := mem_filter.mp p
  have sub := mem_powerset.mp i
  have lim (D) (s : D ⊆ H) (f : ¬takes u a D) : worth (u a) D ≤ worth (u a) K :=
    k D (mem_filter.mpr ⟨mem_powerset.mpr s,f⟩)
  refine ⟨K,sub,nk,?_,lim⟩
  by_contra bad
  obtain ⟨L,e,x,y⟩ := break_ok bad
  rw [union_sdiff_of_subset sub] at e y
  have take (D) (d : D ⊆ H) (g : worth (u a) K < worth (u a) D) : takes u a D :=
    Classical.byContradiction (fun h => g.not_ge (lim _ d h))
  exact no ⟨_,_,disjoint_sdiff,union_sdiff_of_subset e,take _ e x,take _ sdiff_subset y⟩
end E3130.Joint

theorem epmms_missing_turn_ceiling {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a : Fin 4) (A B X Y : Goods m) (p : four A B X Y)
    (mm : missing (u a) X) (bx : worth (u a) X ≤ worth (u a) B)
    (rx : ¬ takes u a X) (no : ¬ double u a (B ∪ X)) :
    ∃ K ⊆ B ∪ X, ¬takes u a K ∧ testsHigh (u a) X (A ∪ Y) K ∧
      ∀ D ⊆ B ∪ X, ¬takes u a D → worth (u a) D ≤ worth (u a) K ∧
        ∀ S ⊆ A ∪ Y, worth (u a) X < worth (u a) S → worth (u a) D < worth (u a) S := by
  obtain ⟨K,k,nk,okK,lim⟩ := highestRejected rx no
  have f := p.ab.bc.replace disjoint_sdiff (union_sdiff_of_subset k)
  have t := rejectsHigh hu p mm bx f (lim X subset_union_right rx) okK nk
  refine ⟨K,k,nk,t,?_⟩
  intro D ds nd
  have b := lim D ds nd
  exact ⟨b,fun _ ss g => b.trans_lt (t.price f ss g)⟩
