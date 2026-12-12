import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphInduceDecidableAdj
import AFTD.Kb.Tcs.DigraphClosedOutNbr
import AFTD.Kb.Tcs.DigraphInduce

/-!
# digraph_quasikernel_extension_neighborhood_cover

Topic: graphs   Node: b6eaa9b83369

Provenance: helper lemma. arXiv:2612.16059 Lemma 2.1

Given a finite directed graph F, a vertex subset I, and a subset R of the induced subdigraph F' on the vertices outside the closed out-neighborhood of I, the closed out-neighborhood in F of the union Q of R and the set I₀ of vertices in I with no in-neighbors in R contains both I and the closed out-neighborhood of R in F'.
-/

/-- The closed out-neighborhood of Q = R ∪ I₀ covers I and the closed out-neighborhood of R in F'. -/
theorem digraph_quasikernel_extension_neighborhood_cover
    {V : Type*} [Fintype V] [DecidableEq V] (F : Digraph V) [DecidableRel F.Adj]
    (I : Finset V) :
    let S : Finset V := Finset.univ \ digraph_closed_out_nbr F I
    let F' : Digraph S := digraph_induce F S
    ∀ (R : Finset S),
      let I₀ : Finset V := I.filter (fun u => ∀ v ∈ R, ¬ F.Adj v.1 u)
      let Q : Finset V := R.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ I₀
      I ∪ (digraph_closed_out_nbr F' R).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ digraph_closed_out_nbr F Q := by
  intro S F' R I₀ Q
  have hR_Q : ∀ r ∈ R, (r : S).1 ∈ Q := by
    intro r hr
    simp only [Q, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    left
    exact ⟨r, hr, rfl⟩
  rw [Finset.union_subset_iff]
  constructor
  · intro u hu
    simp only [digraph_closed_out_nbr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hu₀ : u ∈ I₀
    · left
      simp only [Q, Finset.mem_union]
      right
      exact hu₀
    · right
      simp only [I₀, Finset.mem_filter, hu, true_and] at hu₀
      push Not at hu₀
      rcases hu₀ with ⟨r, hr, hadj⟩
      exact ⟨r.1, hR_Q r hr, hadj⟩
  · intro u hu
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu
    rcases hu with ⟨y, hy, rfl⟩
    simp only [digraph_closed_out_nbr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy ⊢
    rcases hy with (hyR | ⟨r, hrR, hadj⟩)
    · left
      exact hR_Q y hyR
    · right
      exact ⟨r.1, hR_Q r hrR, hadj⟩
