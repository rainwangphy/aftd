import AFTD.Prelude
import AFTD.Kb.Tcs.LeafMarkingDisjointFactor
import AFTD.Kb.Tcs.LeafMarkingRestrict
import AFTD.Kb.Tcs.LeafResidualSupportSubset
import AFTD.Kb.Tcs.LeafResidualComp
import AFTD.Kb.Tcs.LeafResidualIgnoreInvisible
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# leaf_sequential_core_marking

Topic: combinatorics   Node: 6e29ccdb884e

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Marking two disjoint leaf color sets simultaneously gives the same core objective as first marking one and then the still-visible colors of the second.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_sequential_core_marking (s : ℕ) (F : Finset (Finset V))
    (B C : Finset V) (hBC : Disjoint B C) :
    TransversalLeaf.marking s (TransversalLeaf.visible F (B ∪ C))
        (TransversalLeaf.value s F (B ∪ C)) =
      TransversalLeaf.marking s (TransversalLeaf.visible F B) (fun Q =>
        TransversalLeaf.marking s (TransversalLeaf.visible (TransversalLeaf.residual F B Q) C)
          (TransversalLeaf.value s (TransversalLeaf.residual F B Q) C)) := by
  classical
  let A := TransversalLeaf.visible F B
  let D := TransversalLeaf.visible F C
  have hAD : Disjoint A D := hBC.mono Finset.inter_subset_left Finset.inter_subset_left
  have hvis : TransversalLeaf.visible F (B ∪ C) = A ∪ D := by
    dsimp [TransversalLeaf.visible,A,D]
    exact Finset.union_inter_distrib_right B C (F.biUnion id)
  rw [hvis, leaf_marking_disjoint_factor s A D _ hAD]
  change (∑ Q ∈ A.powerset, (1-Real.exp (-(1/(s:ℝ))))^Q.card *
      (Real.exp (-(1/(s:ℝ))))^(A.card-Q.card) *
      TransversalLeaf.marking s D (fun R => TransversalLeaf.value s F (B ∪ C) (Q ∪ R))) =
    ∑ Q ∈ A.powerset, (1-Real.exp (-(1/(s:ℝ))))^Q.card *
      (Real.exp (-(1/(s:ℝ))))^(A.card-Q.card) *
      TransversalLeaf.marking s (TransversalLeaf.visible (TransversalLeaf.residual F B Q) C)
        (TransversalLeaf.value s (TransversalLeaf.residual F B Q) C)
  apply Finset.sum_congr rfl
  intro Q hQ
  have hQ := Finset.mem_powerset.mp hQ
  have hQB : Q ⊆ B := hQ.trans Finset.inter_subset_left
  let FQ := TransversalLeaf.residual F B Q
  let K := TransversalLeaf.visible FQ C
  have hKD : K ⊆ D := Finset.inter_subset_inter_left (leaf_residual_support_subset F B Q)
  congr 1
  calc
    TransversalLeaf.marking s D (fun R => TransversalLeaf.value s F (B ∪ C) (Q ∪ R)) =
        TransversalLeaf.marking s D (fun R => TransversalLeaf.value s FQ C (R ∩ K)) := by
      unfold TransversalLeaf.marking
      apply Finset.sum_congr rfl
      intro R hR
      have hR := Finset.mem_powerset.mp hR
      have hRC : R ⊆ C := hR.trans Finset.inter_subset_left
      have hRK : R ∩ K = R ∩ FQ.biUnion id := by
        dsimp [K, TransversalLeaf.visible]
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxR, _, hxF⟩
          exact ⟨hxR, hxF⟩
        · rintro ⟨hxR, hxF⟩
          exact ⟨hxR, hRC hxR, hxF⟩
      congr 1
      unfold TransversalLeaf.value
      change uniform_minimal_transversal_weight s (TransversalLeaf.residual F (B ∪ C) (Q ∪ R)) =
        uniform_minimal_transversal_weight s (TransversalLeaf.residual FQ C (R ∩ K))
      rw [← leaf_residual_comp F B C Q R hBC hRC]
      change uniform_minimal_transversal_weight s (TransversalLeaf.residual FQ C R) =
        uniform_minimal_transversal_weight s (TransversalLeaf.residual FQ C (R ∩ K))
      rw [hRK, ← leaf_residual_ignore_invisible]
    _ = TransversalLeaf.marking s K (TransversalLeaf.value s FQ C) :=
      leaf_marking_restrict s K D (TransversalLeaf.value s FQ C) hKD
