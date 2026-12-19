import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticGraphPartitionCount
import AFTD.Kb.Tcs.QuarticIncidenceConnectivityCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount

/-!
# quartic_pair_flexibility_of_opposite_turns

Topic: graphs   Node: 80726dd04ba8

Provenance: helper lemma. OP-3798. This is the elementary final step of the route through quartic_opposite_turn_pins.

In a finite simple graph suppose every vertex u and edge f away from u admit two other pins i,j away from u, with repetitions allowed, and a two-edge subset L of the star S. Both the count of Hamilton decompositions in which the cycle containing f contains i,j and meets S in L and the corresponding count for S minus L are odd. Then every two distinct edges occur together in one Hamilton decomposition and separately in another.
-/

open Q3798Graph Q3798Fourier Finset in
open scoped Classical in
theorem quartic_pair_flexibility_of_opposite_turns {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph I) [DecidableRel G.Adj]
    (h : ∀ (u : I) (f : G.edgeSet), f ∉ Q3798Graph.star G u →
      let S := Q3798Graph.star G u
      let P := fun (i j : G.edgeSet) (L : Finset G.edgeSet) =>
        ∑ X ∈ parts G tour, if f∈X ∧ i∈X ∧ j∈X ∧ X∩S=L then (1:F) else 0
      ∃ (i j : G.edgeSet) (L : Finset G.edgeSet), i∉S ∧ j∉S ∧ L⊆S ∧ L.card=2 ∧
        P i j L=1 ∧ P i j (S \ L)=1) :
    ∀ e f : G.edgeSet, e ≠ f →
      (∃ A B : SimpleGraph I, Disjoint A B ∧ A ⊔ B = G ∧ tour A ∧ tour B ∧
        e.val∈A.edgeSet ∧ f.val∈A.edgeSet) ∧
      (∃ A B : SimpleGraph I, Disjoint A B ∧ A ⊔ B = G ∧ tour A ∧ tour B ∧
        e.val∈A.edgeSet ∧ f.val∈B.edgeSet) := by
  intro e f hne
  obtain ⟨a, b, he, -, hab⟩ := Q3798Graph.ends G e
  have hea : e ∈ Q3798Graph.star G a := by simp [Q3798Graph.star, he]
  have heb : e ∈ Q3798Graph.star G b := by simp [Q3798Graph.star, he]
  have ⟨u, hf_not_star, he_star⟩ : ∃ u : I, f ∉ Q3798Graph.star G u ∧ e ∈ Q3798Graph.star G u := by
    by_cases hfa : f ∈ Q3798Graph.star G a
    · refine ⟨b, ?_, heb⟩
      intro hfb
      obtain ⟨c, d, hf, -, -⟩ := Q3798Graph.ends G f
      have ma : a ∈ (f : Sym2 I) := by simpa [Q3798Graph.star] using hfa
      have mb : b ∈ (f : Sym2 I) := by simpa [Q3798Graph.star] using hfb
      rw [hf] at ma mb
      simp only [Sym2.mem_iff] at ma mb
      have hfe : (f : Sym2 I) = s(a, b) := by
        rw [hf]
        rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
        · contradiction
        · rfl
        · rw [Sym2.eq_swap]
        · contradiction
      have : e = f := Subtype.ext (he.trans hfe.symm)
      exact hne this
    · exact ⟨a, hfa, hea⟩
  obtain ⟨i, j, L, -, -, -, -, hPL, hPSL⟩ := h u f hf_not_star
  dsimp only at hPL hPSL
  have hneL : (∑ X ∈ parts G tour, if f∈X ∧ i∈X ∧ j∈X ∧ X∩Q3798Graph.star G u=L then (1:F) else 0) ≠ 0 := by
    rw [hPL]
    decide
  obtain ⟨X, hXparts, hXcond⟩ := exists_ne_zero_of_sum_ne_zero hneL
  split at hXcond
  · rename_i hX
    have hneSL : (∑ X ∈ parts G tour, if f∈X ∧ i∈X ∧ j∈X ∧ X∩Q3798Graph.star G u=Q3798Graph.star G u \ L then (1:F) else 0) ≠ 0 := by
      rw [hPSL]
      decide
    obtain ⟨Y, hYparts, hYcond⟩ := exists_ne_zero_of_sum_ne_zero hneSL
    split at hYcond
    · rename_i hY
      have hfX : f ∈ X := hX.1
      have hfY : f ∈ Y := hY.1
      have hXL : X ∩ Q3798Graph.star G u = L := hX.2.2.2
      have hYS : Y ∩ Q3798Graph.star G u = Q3798Graph.star G u \ L := hY.2.2.2
      have h_cases : (e ∈ X ∧ e ∉ Y) ∨ (e ∈ Y ∧ e ∉ X) := by
        by_cases heL : e ∈ L
        · left
          have heX : e ∈ X := by
            have : e ∈ X ∩ Q3798Graph.star G u := by rw [hXL]; exact heL
            exact (mem_inter.mp this).1
          have henotY : e ∉ Y := by
            intro heY
            have : e ∈ Y ∩ Q3798Graph.star G u := mem_inter.mpr ⟨heY, he_star⟩
            rw [hYS, mem_sdiff] at this
            exact this.2 heL
          exact ⟨heX, henotY⟩
        · right
          have heY : e ∈ Y := by
            have : e ∈ Y ∩ Q3798Graph.star G u := by
              rw [hYS, mem_sdiff]
              exact ⟨he_star, heL⟩
            exact (mem_inter.mp this).1
          have henotX : e ∉ X := by
            intro heX
            have : e ∈ X ∩ Q3798Graph.star G u := mem_inter.mpr ⟨heX, he_star⟩
            rw [hXL] at this
            exact heL this
          exact ⟨heY, henotX⟩
      constructor
      · rcases h_cases with ⟨heX, -⟩ | ⟨heY, -⟩
        · refine ⟨graph G X, graph G Xᶜ, (graph_pair G X).1, (graph_pair G X).2,
            ((parts_mem G tour X).mp hXparts).1, ((parts_mem G tour X).mp hXparts).2,
            (graph_mem G X e).mpr heX, (graph_mem G X f).mpr hfX⟩
        · refine ⟨graph G Y, graph G Yᶜ, (graph_pair G Y).1, (graph_pair G Y).2,
            ((parts_mem G tour Y).mp hYparts).1, ((parts_mem G tour Y).mp hYparts).2,
            (graph_mem G Y e).mpr heY, (graph_mem G Y f).mpr hfY⟩
      · rcases h_cases with ⟨-, henotY⟩ | ⟨-, henotX⟩
        · refine ⟨graph G Yᶜ, graph G Y, (graph_pair G Y).1.symm, by rw [sup_comm, (graph_pair G Y).2],
            ((parts_mem G tour Y).mp hYparts).2, ((parts_mem G tour Y).mp hYparts).1,
            (graph_mem G Yᶜ e).mpr (mem_compl.mpr henotY), (graph_mem G Y f).mpr hfY⟩
        · refine ⟨graph G Xᶜ, graph G X, (graph_pair G X).1.symm, by rw [sup_comm, (graph_pair G X).2],
            ((parts_mem G tour X).mp hXparts).2, ((parts_mem G tour X).mp hXparts).1,
            (graph_mem G Xᶜ e).mpr (mem_compl.mpr henotX), (graph_mem G X f).mpr hfX⟩
    · contradiction
  · contradiction
