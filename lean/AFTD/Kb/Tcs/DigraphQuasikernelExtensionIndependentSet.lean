import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphClosedOutNbr
import AFTD.Kb.Tcs.DigraphInduce

/-!
# digraph_quasikernel_extension_independent_set

Topic: graphs   Node: 5b5784d5e2fc

Provenance: helper lemma. arXiv:2612.16059 Lemma 2.1

Given an independent set I in a finite directed graph F and a subset R of the induced subdigraph F' on the vertices outside the closed out-neighborhood of I such that R is independent in F', the union of R and the set I₀ of vertices in I that have no in-neighbors in R is independent in F.
-/

/-- The candidate extension Q = R ∪ I₀ is independent in F. -/
theorem digraph_quasikernel_extension_independent_set
    {V : Type*} [Fintype V] [DecidableEq V] (F : Digraph V) [DecidableRel F.Adj]
    (I : Finset V) (hindI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ F.Adj u v) :
    let S : Finset V := Finset.univ \ digraph_closed_out_nbr F I
    let F' : Digraph S := digraph_induce F S
    ∀ (R : Finset S) (hindR : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ F'.Adj u v),
      let I₀ : Finset V := I.filter (fun u => ∀ v ∈ R, ¬ F.Adj v.1 u)
      let Q : Finset V := R.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ I₀
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ F.Adj u v := by
  intro S F' R hindR I₀ Q u hu v hv hne hadj
  simp only [Q, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hv
  simp only [I₀, Finset.mem_filter] at hu hv
  rcases hu with (⟨u', hu'R, rfl⟩ | ⟨huI, -⟩) <;>
  rcases hv with (⟨v', hv'R, rfl⟩ | ⟨hvI, hv_not_adj⟩)
  · -- Case 1: u' ∈ R, v' ∈ R
    have hne' : u' ≠ v' := by
      rintro rfl
      exact hne rfl
    have : ¬ F'.Adj u' v' := hindR u' hu'R v' hv'R hne'
    exact this hadj
  · -- Case 2: u' ∈ R, v ∈ I₀
    exact hv_not_adj u' hu'R hadj
  · -- Case 3: u ∈ I₀, v' ∈ R
    have hS := v'.2
    rw [Finset.mem_sdiff] at hS
    have h_in_closed : v'.1 ∈ digraph_closed_out_nbr F I := by
      simp only [digraph_closed_out_nbr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      right
      exact ⟨u, huI, hadj⟩
    exact hS.2 h_in_closed
  · -- Case 4: u ∈ I₀, v ∈ I₀
    exact hindI u huI v hvI hne hadj
