import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkArbitraryTwoPathIndexBlocks
import AFTD.Kb.Tcs.SimpleWalkPendantAllCoreLoadFormula
import AFTD.Kb.Tcs.SimpleWalkTwoPendantCoreSuperposition
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.Potential

/-!
# simple_walk_symmetric_core_two_path_index_formula

Topic: graphs   Node: 95fd9c44c148

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

On a core whose hitting matrix equals m times a symmetric kernel R, the two-path index is an explicit function of R and the two path lengths. Its loaded core half-commute is (m+a+b)R, and its antisymmetric displacement is the difference of the potential aR(·,r)+bR(·,s).
-/

open Finset SplitArmBlocks
namespace ArmSeparation
def potential {p : ℕ} (R : Fin p → Fin p → ℚ) (a b : ℕ) (r s v : Fin p) : ℚ :=
  (a:ℚ)*R v r + (b:ℚ)*R v s
def dip {V : Type*} (P : V → ℚ) (x y : V) := P y-P x
end ArmSeparation
open ArmSeparation

theorem simple_walk_symmetric_core_two_path_index_formula {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected)
    (hm : 0 < G.edgeFinset.card) (R : Fin p → Fin p → ℚ)
    (hs : ∀ x y, R y x=R x y) (hh : ∀ x y, simple_walk_mean_hit G x y = (G.edgeFinset.card:ℚ)*R x y)
    (a b : ℕ) (r s : Fin p) (ha : 0<a) (hb : 0<b) :
    let M : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
    let K := fun x y => M*R x y
    let D := dip (potential R a b r s)
    simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)) =
      Within M a+Within M b+baseBlock K D+mixedBlock M K D r a+mixedBlock M K D s b+crossBlock M K D r s a b := by
  apply simple_walk_arbitrary_two_path_index_blocks G hc a b r s ha hb
  · intro v w; rw [hs v w]
  · intro v w; dsimp only [ArmSeparation.dip]; ring
  · intro v w
    have h := simple_walk_two_pendant_core_superposition a b G r s v w ha hb hc
    rw [simple_walk_pendant_all_core_load_formula G hc r v w a ha hm,simple_walk_pendant_all_core_load_formula G hc s v w b hb hm] at h
    simp only [hh] at h
    have hm' : (G.edgeFinset.card:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    dsimp only [ArmSeparation.dip,ArmSeparation.potential]; push_cast
    field_simp [hm'] at h
    linear_combination h
