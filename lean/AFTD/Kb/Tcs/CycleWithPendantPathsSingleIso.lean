import AFTD.Prelude
import AFTD.Kb.Tcs.CycleWithPendantPaths
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.CycleCommonRootCompressWithinTwoGroups
import AFTD.Kb.Tcs.CyclePendantPathsDirectedHitKernel
import AFTD.Kb.Tcs.SimpleWalkPendantResistancePotentialExtension

/-!
# cycle_with_pendant_paths_single_iso

Topic: graphs   Node: 86bc90168f91

Provenance: helper lemma. AFTD fixed-order unicyclic hitting-time-index question OP-3056, following the all-pairs index in arXiv:2611.34295, Section 3.

With one arm the simultaneous construction is isomorphic to the existing single pendant-path attachment, including q=0.
-/

open SimpleGraph Finset
namespace UnicyclicForest
def lengthIso {V : Type} (G : SimpleGraph V) (r : V) {a b : ℕ} (h : a=b) :
    tree_attach_pendant_path a G r ≃g tree_attach_pendant_path b G r := by subst b;exact SimpleGraph.Iso.refl

theorem zero_one (g k : ℕ) (hg : 0 < g) (hk : k≤1) (L : Fin k → ℕ) (r : Fin k → Fin g) (o : Fin g) :
    Nonempty (cycle_with_pendant_paths g k L r ≃g tree_attach_pendant_path (∑ i,L i) (cycleGraph g) o) := by
  interval_cases k
  · exact ⟨((CycleMany.baseIso g L r).symm.trans (CycleArmKernel.zeroIso _ o)).trans
        (lengthIso _ o (by simp))⟩
  · let s := r 0
    let q := L 0
    let t := CycleMany.baseIso g (CycleMany.tail L) (CycleMany.tail r)
    let f := UnicyclicLeaf.attachCongr q t s
    let e := (CycleMany.stepIso g 0 L r).symm.trans f.symm
    obtain ⟨w⟩ := UnicyclicLeaf.root_independent g q hg s o
    exact ⟨(e.trans w).trans (lengthIso _ o (by simp [q,Fin.sum_univ_one]))⟩
end UnicyclicForest

theorem cycle_with_pendant_paths_single_iso (g q : ℕ) (r : Fin g) :
    Nonempty (cycle_with_pendant_paths g 1 (fun _ => q) (fun _ => r) ≃g
      tree_attach_pendant_path q (SimpleGraph.cycleGraph g) r) := by
  obtain ⟨e⟩ := UnicyclicForest.zero_one g 1 (by have := r.isLt;omega) (by decide) (fun _ => q) (fun _ => r) r
  exact ⟨e.trans (UnicyclicForest.lengthIso _ r (by simp [Fin.sum_univ_one]))⟩
