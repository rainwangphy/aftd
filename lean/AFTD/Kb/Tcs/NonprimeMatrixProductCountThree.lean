import AFTD.Prelude
import AFTD.Kb.Tcs.NonprimeMatrixProductCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphIsNonprimeFactorable

/-!
# nonprime_matrix_product_count_three

Topic: graphs   Node: a9db63e66405

Provenance: helper lemma. arXiv:2512.24864; memory experiment 64387

The count nonprime_matrix_product_count 3 of nonprime factorable graphs on 3 vertices is equal to 0.
-/

open scoped Classical

lemma nonprime_matrix_product_count_three_card_zero
    (h : ∀ G : SimpleGraph (Fin 3), ¬ simple_graph_is_nonprime_factorable G) :
    nonprime_matrix_product_count 3 = 0 := by
  unfold nonprime_matrix_product_count
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨G, hG⟩ => h G hG⟩

lemma nonprime_matrix_product_count_three_not_conn (G : SimpleGraph (Fin 3)) (v : Fin 3)
    (h_iso : ∀ w, ¬ G.Adj v w) : ¬ G.Connected := by
  intro hconn
  obtain ⟨w, hvw⟩ : ∃ w : Fin 3, w ≠ v := exists_ne v
  have hr : G.Reachable v w := hconn.preconnected v w
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact hvw.symm rfl
  | cons h _ => exact h_iso _ h

lemma nonprime_matrix_product_count_three_G_no_adj_H (G H K : SimpleGraph (Fin 3))
    (hprod : G.adjMatrix ℤ = H.adjMatrix ℤ * K.adjMatrix ℤ)
    (u : Fin 3) (hH : ∀ w, ¬ H.Adj u w) (w : Fin 3) : ¬ G.Adj u w := by
  intro hG
  have h_val : G.adjMatrix ℤ u w = 1 := by simp [SimpleGraph.adjMatrix_apply, hG]
  have hprod_uw : (H.adjMatrix ℤ * K.adjMatrix ℤ) u w = 1 := by rw [← hprod, h_val]
  rw [Matrix.mul_apply] at hprod_uw
  have hzero : ∀ k : Fin 3, H.adjMatrix ℤ u k = 0 := by
    intro k
    simp [SimpleGraph.adjMatrix_apply, hH k]
  have hsum : ∑ k : Fin 3, H.adjMatrix ℤ u k * K.adjMatrix ℤ k w = 0 := by
    simp_rw [hzero, zero_mul, Finset.sum_const_zero]
  linarith

lemma nonprime_matrix_product_count_three_G_no_adj_K (G H K : SimpleGraph (Fin 3))
    (hprod : G.adjMatrix ℤ = H.adjMatrix ℤ * K.adjMatrix ℤ)
    (w : Fin 3) (hK : ∀ k, ¬ K.Adj k w) (u : Fin 3) : ¬ G.Adj u w := by
  intro hG
  have h_val : G.adjMatrix ℤ u w = 1 := by simp [SimpleGraph.adjMatrix_apply, hG]
  have hprod_uw : (H.adjMatrix ℤ * K.adjMatrix ℤ) u w = 1 := by rw [← hprod, h_val]
  rw [Matrix.mul_apply] at hprod_uw
  have hzero : ∀ k : Fin 3, K.adjMatrix ℤ k w = 0 := by
    intro k
    simp [SimpleGraph.adjMatrix_apply, hK k]
  have hsum : ∑ k : Fin 3, H.adjMatrix ℤ u k * K.adjMatrix ℤ k w = 0 := by
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]
  linarith

lemma nonprime_matrix_product_count_three_disjoint (G H K : SimpleGraph (Fin 3))
    (hprod : G.adjMatrix ℤ = H.adjMatrix ℤ * K.adjMatrix ℤ)
    (u v : Fin 3) (hH : H.Adj u v) (hK : K.Adj u v) : False := by
  have hdiag : G.adjMatrix ℤ u u = 0 := by simp [SimpleGraph.adjMatrix_apply]
  have hprod_uu : (H.adjMatrix ℤ * K.adjMatrix ℤ) u u = 0 := by rw [← hprod, hdiag]
  rw [Matrix.mul_apply] at hprod_uu
  have hnonneg : ∀ w : Fin 3, 0 ≤ H.adjMatrix ℤ u w * K.adjMatrix ℤ w u := by
    intro w
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hterm : 0 < H.adjMatrix ℤ u v * K.adjMatrix ℤ v u := by
    simp only [SimpleGraph.adjMatrix_apply, hH, hK.symm, ite_true]
    norm_num
  have hle : H.adjMatrix ℤ u v * K.adjMatrix ℤ v u ≤ ∑ w, H.adjMatrix ℤ u w * K.adjMatrix ℤ w u :=
    Finset.single_le_sum (fun w _ => hnonneg w) (Finset.mem_univ v)
  linarith

lemma nonprime_matrix_product_count_three_adj_zero (H : SimpleGraph (Fin 3)) (h : ∃ w, H.Adj 0 w) :
    H.Adj 0 1 ∨ H.Adj 0 2 := by
  obtain ⟨w, hw⟩ := h
  fin_cases w
  · exact (H.irrefl hw).elim
  · exact Or.inl hw
  · exact Or.inr hw

lemma nonprime_matrix_product_count_three_adj_one (H : SimpleGraph (Fin 3)) (h : ∃ w, H.Adj 1 w) :
    H.Adj 0 1 ∨ H.Adj 1 2 := by
  obtain ⟨w, hw⟩ := h
  fin_cases w
  · exact Or.inl hw.symm
  · exact (H.irrefl hw).elim
  · exact Or.inr hw

lemma nonprime_matrix_product_count_three_adj_two (H : SimpleGraph (Fin 3)) (h : ∃ w, H.Adj 2 w) :
    H.Adj 0 2 ∨ H.Adj 1 2 := by
  obtain ⟨w, hw⟩ := h
  fin_cases w
  · exact Or.inl hw.symm
  · exact Or.inr hw.symm
  · exact (H.irrefl hw).elim

lemma nonprime_matrix_product_count_three_pigeonhole (a b c a' b' c' : Prop)
    (hH : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c))
    (hK : (a' ∧ b') ∨ (a' ∧ c') ∨ (b' ∧ c'))
    (na : ¬ (a ∧ a')) (nb : ¬ (b ∧ b')) (nc : ¬ (c ∧ c')) : False := by
  tauto

/-- There are no nonprime factorable graphs on 3 vertices: N(3) = 0. -/
theorem nonprime_matrix_product_count_three :
    nonprime_matrix_product_count 3 = 0 := by
  classical
  apply nonprime_matrix_product_count_three_card_zero
  intro G hG
  rcases hG with ⟨hconn, H, K, hprod, -, -⟩
  have hexH : ∀ u : Fin 3, ∃ w, H.Adj u w := by
    intro u
    by_contra hc
    have hH_iso : ∀ w, ¬ H.Adj u w := fun w hw => hc ⟨w, hw⟩
    have hG_iso : ∀ w, ¬ G.Adj u w :=
      nonprime_matrix_product_count_three_G_no_adj_H G H K hprod u hH_iso
    exact nonprime_matrix_product_count_three_not_conn G u hG_iso hconn
  have hexK : ∀ w : Fin 3, ∃ k, K.Adj w k := by
    intro w
    by_contra hc
    have hK_iso : ∀ k, ¬ K.Adj k w := fun k hk => hc ⟨k, hk.symm⟩
    have hG_iso : ∀ u, ¬ G.Adj w u := by
      intro u hu
      exact nonprime_matrix_product_count_three_G_no_adj_K G H K hprod w hK_iso u hu.symm
    exact nonprime_matrix_product_count_three_not_conn G w hG_iso hconn
  have hH0 := nonprime_matrix_product_count_three_adj_zero H (hexH 0)
  have hH1 := nonprime_matrix_product_count_three_adj_one H (hexH 1)
  have hH2 := nonprime_matrix_product_count_three_adj_two H (hexH 2)
  have hK0 := nonprime_matrix_product_count_three_adj_zero K (hexK 0)
  have hK1 := nonprime_matrix_product_count_three_adj_one K (hexK 1)
  have hK2 := nonprime_matrix_product_count_three_adj_two K (hexK 2)
  have hH_pair : (H.Adj 0 1 ∧ H.Adj 0 2) ∨ (H.Adj 0 1 ∧ H.Adj 1 2) ∨ (H.Adj 0 2 ∧ H.Adj 1 2) := by
    rcases hH0 with h0 | h0 <;> rcases hH1 with h1 | h1 <;> rcases hH2 with h2 | h2 <;> tauto
  have hK_pair : (K.Adj 0 1 ∧ K.Adj 0 2) ∨ (K.Adj 0 1 ∧ K.Adj 1 2) ∨ (K.Adj 0 2 ∧ K.Adj 1 2) := by
    rcases hK0 with k0 | k0 <;> rcases hK1 with k1 | k1 <;> rcases hK2 with k2 | k2 <;> tauto
  have na : ¬ (H.Adj 0 1 ∧ K.Adj 0 1) := fun ⟨h1, k1⟩ =>
    nonprime_matrix_product_count_three_disjoint G H K hprod 0 1 h1 k1
  have nb : ¬ (H.Adj 0 2 ∧ K.Adj 0 2) := fun ⟨h1, k1⟩ =>
    nonprime_matrix_product_count_three_disjoint G H K hprod 0 2 h1 k1
  have nc : ¬ (H.Adj 1 2 ∧ K.Adj 1 2) := fun ⟨h1, k1⟩ =>
    nonprime_matrix_product_count_three_disjoint G H K hprod 1 2 h1 k1
  exact nonprime_matrix_product_count_three_pigeonhole _ _ _ _ _ _ hH_pair hK_pair na nb nc
