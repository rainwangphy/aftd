import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphClosedOutNbr
import AFTD.Kb.Tcs.DigraphInduce

/-!
# digraph_quasikernel_extension_two_dominating

Topic: graphs   Node: 8b57ecd2164d

Provenance: helper lemma. arXiv:2612.16059 Lemma 2.1

Given a finite directed graph F, a vertex subset I, and a 2-dominating set R in the induced subdigraph F' on the vertices outside the closed out-neighborhood of I, the union of R and the set I₀ of vertices in I that have no in-neighbors in R 2-dominates every vertex in F.
-/

/-- The candidate extension Q = R ∪ I₀ is 2-dominating in F. -/
theorem digraph_quasikernel_extension_two_dominating
    {V : Type*} [Fintype V] [DecidableEq V] (F : Digraph V) [DecidableRel F.Adj]
    (I : Finset V) :
    let S : Finset V := Finset.univ \ digraph_closed_out_nbr F I
    let F' : Digraph S := digraph_induce F S
    ∀ (R : Finset S) (hcovR : ∀ v, ∃ u ∈ R, u = v ∨ F'.Adj u v ∨ ∃ w, F'.Adj u w ∧ F'.Adj w v),
      let I₀ : Finset V := I.filter (fun u => ∀ v ∈ R, ¬ F.Adj v.1 u)
      let Q : Finset V := R.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ I₀
      ∀ v : V, ∃ u ∈ Q, u = v ∨ F.Adj u v ∨ ∃ w, F.Adj u w ∧ F.Adj w v := by
  intro S F' R hcovR I₀ Q v
  have hR_Q : ∀ r ∈ R, (r : S).1 ∈ Q := by
    intro r hr
    simp only [Q, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    left
    exact ⟨r, hr, rfl⟩
  have hI₀_Q : ∀ u ∈ I₀, u ∈ Q := by
    intro u hu
    simp only [Q, Finset.mem_union]
    right
    exact hu
  by_cases hv_in : v ∈ digraph_closed_out_nbr F I
  · simp only [digraph_closed_out_nbr, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv_in
    rcases hv_in with (hvI | ⟨x, hxI, hadj_xv⟩)
    · by_cases hvI₀ : v ∈ I₀
      · exact ⟨v, hI₀_Q v hvI₀, Or.inl rfl⟩
      · simp only [I₀, Finset.mem_filter, hvI, true_and] at hvI₀
        push Not at hvI₀
        rcases hvI₀ with ⟨r, hrR, hadj⟩
        exact ⟨r.1, hR_Q r hrR, Or.inr (Or.inl hadj)⟩
    · by_cases hxI₀ : x ∈ I₀
      · exact ⟨x, hI₀_Q x hxI₀, Or.inr (Or.inl hadj_xv)⟩
      · simp only [I₀, Finset.mem_filter, hxI, true_and] at hxI₀
        push Not at hxI₀
        rcases hxI₀ with ⟨r, hrR, hadj_rx⟩
        exact ⟨r.1, hR_Q r hrR, Or.inr (Or.inr ⟨x, hadj_rx, hadj_xv⟩)⟩
  · have hvS : v ∈ S := by
      simp [S, hv_in]
    rcases hcovR ⟨v, hvS⟩ with ⟨u, huR, hu_cases⟩
    use u.1, hR_Q u huR
    rcases hu_cases with (h1 | h2 | ⟨w, hw1, hw2⟩)
    · left
      exact congr_arg Subtype.val h1
    · right; left
      exact h2
    · right; right
      exact ⟨w.1, hw1, hw2⟩
