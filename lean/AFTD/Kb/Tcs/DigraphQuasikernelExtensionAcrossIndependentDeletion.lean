import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphInduceDecidableAdj
import AFTD.Kb.Tcs.DigraphQuasikernelExtensionIndependentSet
import AFTD.Kb.Tcs.DigraphQuasikernelExtensionTwoDominating
import AFTD.Kb.Tcs.DigraphQuasikernelExtensionNeighborhoodCover
import AFTD.Kb.Tcs.DigraphClosedOutNbr
import AFTD.Kb.Tcs.DigraphInduce
import AFTD.Kb.Tcs.DigraphIsQuasiKernel

/-!
# digraph_quasikernel_extension_across_independent_deletion

Topic: graphs   Node: 08ca55990b9f

Provenance: formalization of a published result. Source: arXiv:2612.16059 Lemma 2.1

Let F be a finite directed graph, let I be an independent vertex set in F, and let F' = F - N_F^+[I]. Every quasi-kernel R of F' extends to a quasi-kernel Q of F satisfying R ⊆ Q and I ∪ N_{F'}^+[R] ⊆ N_F^+[Q].
-/

/-- Every quasi-kernel of F - N_F^+[I] extends to a quasi-kernel of F covering I and its residual neighborhood. -/
theorem digraph_quasikernel_extension_across_independent_deletion
    {V : Type*} [Fintype V] [DecidableEq V] (F : Digraph V) [DecidableRel F.Adj]
    (I : Finset V) (hindI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ F.Adj u v) :
    let S : Finset V := Finset.univ \ digraph_closed_out_nbr F I
    let F' : Digraph S := digraph_induce F S
    ∀ (R : Finset S), digraph_is_quasi_kernel F' R →
      ∃ Q : Finset V, digraph_is_quasi_kernel F Q ∧
        R.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Q ∧
        I ∪ (digraph_closed_out_nbr F' R).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ digraph_closed_out_nbr F Q := by
  intro S F' R hR
  let I₀ : Finset V := I.filter (fun u => ∀ v ∈ R, ¬ F.Adj v.1 u)
  let Q : Finset V := R.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ I₀
  refine ⟨Q, ⟨digraph_quasikernel_extension_independent_set F I hindI R hR.1,
              digraph_quasikernel_extension_two_dominating F I R hR.2⟩,
          Finset.subset_union_left,
          digraph_quasikernel_extension_neighborhood_cover F I R⟩
