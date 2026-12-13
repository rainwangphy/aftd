import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedMu
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSet
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetBalancedGapBound
import AFTD.Kb.Tcs.F

/-!
# conjecture_51_two_connected_root_containing_subgraphs

Topic: graphs   Node: cac7abbf312b

Provenance: formalization of a published result. Source: arXiv:2612.00029 Conjecture 51

Let B be a 2-connected finite simple graph on a finite vertex type V, and let S be a nonempty finset of vertices. Then the number of connected induced vertex subsets of B containing S is at least 1 + μ_{|S|}(|V| - |S|).
-/

lemma conjecture_51_induce_univ_connected {V : Type*} [Fintype V] (B : SimpleGraph V) (hconn : B.Connected) :
    (B.induce (↑(Finset.univ : Finset V) : Set V)).Connected := by
  rw [Finset.coe_univ]
  exact (SimpleGraph.induceUnivIso B).connected_iff.mpr hconn

lemma conjecture_51_induce_singleton_connected {V : Type*} (B : SimpleGraph V) (v : V) :
    (B.induce ({v} : Set V)).Connected where
  preconnected := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x = v := hx
    have hy' : y = v := hy
    subst hx' hy'
    exact SimpleGraph.Reachable.refl _
  nonempty := ⟨⟨v, rfl⟩⟩

lemma conjecture_51_induce_card_one_connected {V : Type*} (B : SimpleGraph V) (S : Finset V) (hS : S.card = 1) :
    (B.induce (↑S : Set V)).Connected := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
  rw [Finset.coe_singleton]
  exact conjecture_51_induce_singleton_connected B v

open scoped Classical in
lemma conjecture_51_count_ge_two_of_two_sets {V : Type*} [Fintype V] (B : SimpleGraph V) (S : Finset V)
    (T1 T2 : Finset V) (hne : T1 ≠ T2)
    (hT1_sub : S ⊆ T1) (hT1_conn : (B.induce (T1 : Set V)).Connected)
    (hT2_sub : S ⊆ T2) (hT2_conn : (B.induce (T2 : Set V)).Connected) :
    2 ≤ connected_vertex_subset_count_through_set B S := by
  let F : Finset (Finset V) := {T : Finset V | S ⊆ T ∧ (B.induce (T : Set V)).Connected}
  have h1 : T1 ∈ F := by simp [F, Finset.mem_filter, hT1_sub, hT1_conn]
  have h2 : T2 ∈ F := by simp [F, Finset.mem_filter, hT2_sub, hT2_conn]
  have hsub : ({T1, T2} : Finset (Finset V)) ⊆ F := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({T1, T2} : Finset (Finset V)).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

open scoped Classical in
lemma conjecture_51_count_ge_one_of_set {V : Type*} [Fintype V] (B : SimpleGraph V) (S : Finset V)
    (T : Finset V) (hT_sub : S ⊆ T) (hT_conn : (B.induce (T : Set V)).Connected) :
    1 ≤ connected_vertex_subset_count_through_set B S := by
  let F : Finset (Finset V) := {T : Finset V | S ⊆ T ∧ (B.induce (T : Set V)).Connected}
  have h1 : T ∈ F := by simp [F, Finset.mem_filter, hT_sub, hT_conn]
  have hsub : ({T} : Finset (Finset V)) ⊆ F := Finset.singleton_subset_iff.mpr h1
  have hcard : ({T} : Finset (Finset V)).card = 1 := Finset.card_singleton T
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

/-- Conjecture 51 from arXiv:2612.00029: In any 2-connected finite simple graph B of order k, every non-empty subset S of vertices of size ℓ satisfies N(B)_S ≥ 1 + μ_ℓ(k - ℓ). -/
theorem conjecture_51_two_connected_root_containing_subgraphs
    {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    (hconn : B.Connected)
    (hdel : ∀ v : V, (B.induce ({v}ᶜ : Set V)).Connected)
    (S : Finset V) (hs : S.Nonempty) :
    1 + two_connected_mu S.card (Fintype.card V - S.card) ≤
      connected_vertex_subset_count_through_set B S := by
  by_cases hcard : 3 ≤ Fintype.card V
  · have := two_connected_marked_connected_set_balanced_gap_bound B hcard hconn hdel S hs
    dsimp [two_connected_mu] at *
    omega
  · have htwo : 2 ≤ Fintype.card V := by
      by_contra! h
      interval_cases hc : Fintype.card V
      · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hc
        exact hs.ne_empty (Subsingleton.elim S ∅)
      · have ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hc
        have hne := (hdel v).nonempty
        rcases hne with ⟨⟨x, hx⟩⟩
        exact hx (hv x)
    have hV2 : Fintype.card V = 2 := by omega
    have hs_pos : 0 < S.card := Finset.Nonempty.card_pos hs
    have hs_le : S.card ≤ 2 := by
      rw [← hV2]
      exact Finset.card_le_univ S
    interval_cases hS : S.card
    · dsimp [two_connected_mu]
      rw [hV2]
      change 2 ≤ connected_vertex_subset_count_through_set B S
      have huniv_conn := conjecture_51_induce_univ_connected B hconn
      have hS_conn := conjecture_51_induce_card_one_connected B S hS
      have hne : S ≠ Finset.univ := by
        intro heq
        have := congr_arg Finset.card heq
        rw [Finset.card_univ, hV2, hS] at this
        omega
      exact conjecture_51_count_ge_two_of_two_sets B S S Finset.univ hne (Finset.Subset.refl S) hS_conn (Finset.subset_univ S) huniv_conn
    · dsimp [two_connected_mu]
      rw [hV2]
      change 1 ≤ connected_vertex_subset_count_through_set B S
      have huniv_conn := conjecture_51_induce_univ_connected B hconn
      exact conjecture_51_count_ge_one_of_set B S Finset.univ (Finset.subset_univ S) huniv_conn
