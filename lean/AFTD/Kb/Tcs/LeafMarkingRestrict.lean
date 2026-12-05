import AFTD.Prelude
import AFTD.Kb.Tcs.LeafMarkingDisjointFactor
import AFTD.Kb.Tcs.LeafMarkingConst
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_marking_restrict

Topic: combinatorics   Node: dd88e48405f0

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Integrating marks outside the set relevant to a payoff leaves its expectation unchanged.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_marking_restrict (s : ℕ) (K N : Finset V) (g : Finset V → ℝ)
    (hKN : K ⊆ N) :
    TransversalLeaf.marking s N (fun Q => g (Q ∩ K)) =
      TransversalLeaf.marking s K g := by
  classical
  have hdis : Disjoint K (N \ K) := by
    apply Finset.disjoint_left.mpr
    intro x hxK hx
    exact (Finset.mem_sdiff.mp hx).2 hxK
  calc
    TransversalLeaf.marking s N (fun Q => g (Q ∩ K)) =
        TransversalLeaf.marking s (K ∪ (N \ K)) (fun Q => g (Q ∩ K)) := by
          rw [Finset.union_sdiff_of_subset hKN]
    _ = TransversalLeaf.marking s K (fun Q =>
          TransversalLeaf.marking s (N \ K) (fun R => g ((Q ∪ R) ∩ K))) :=
        leaf_marking_disjoint_factor s K (N \ K) _ hdis
    _ = TransversalLeaf.marking s K g := by
      change (∑ Q ∈ K.powerset, (1-Real.exp (-(1/(s:ℝ))))^Q.card *
          (Real.exp (-(1/(s:ℝ))))^(K.card-Q.card) *
          TransversalLeaf.marking s (N \ K) (fun R => g ((Q ∪ R) ∩ K))) =
        ∑ Q ∈ K.powerset, (1-Real.exp (-(1/(s:ℝ))))^Q.card *
          (Real.exp (-(1/(s:ℝ))))^(K.card-Q.card) * g Q
      apply Finset.sum_congr rfl
      intro Q hQ
      have hQ := Finset.mem_powerset.mp hQ
      congr 1
      have hinner : TransversalLeaf.marking s (N \ K) (fun R => g ((Q ∪ R) ∩ K)) =
          TransversalLeaf.marking s (N \ K) (fun _ => g Q) := by
        unfold TransversalLeaf.marking
        apply Finset.sum_congr rfl
        intro R hR
        have hR := Finset.mem_powerset.mp hR
        have hset : (Q ∪ R) ∩ K = Q := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxQ | hxR, hxK⟩
            · exact hxQ
            · exact False.elim ((Finset.mem_sdiff.mp (hR hxR)).2 hxK)
          · intro hxQ
            exact ⟨Or.inl hxQ, hQ hxQ⟩
        dsimp only
        rw [hset]
      rw [hinner, leaf_marking_const]
