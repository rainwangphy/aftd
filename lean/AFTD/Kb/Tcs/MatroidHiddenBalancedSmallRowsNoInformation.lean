import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree

/-!
# matroid_hidden_balanced_small_rows_no_information

Topic: algorithms   Node: 60acfa72cc0f

Provenance: helper lemma. Balanced supplied-anchor hidden-class model for OP-1998 (arXiv:2611.23624).

If k≥2 colors each occur exactly d≥1 times among kd rows, then any raw query including fewer than 2d−1 rows answers true both before and after any one row is made uncolored, independently of the selected anchors. Consequently no deterministic or randomized adaptive algorithm restricted to such queries can distinguish that positive assignment from its one-hole variant.
-/

theorem matroid_hidden_balanced_small_rows_no_information
    (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (g : Fin (k*d) → Fin k)
    (balanced : ∀ c, (Finset.univ.filter fun i => g i=c).card=d)
    (x : Fin (k*d)) (A : Finset (Fin k)) (S : Finset (Fin (k*d)))
    (hS : S.card < 2*d-1) :
    (A.filter fun c => ∀ i, g i=c → i ∈ S).card ≤ 1 ∧
    (A.filter fun c => ∀ i, i ≠ x → g i=c → i ∈ S).card ≤ 1 := by
  have h_sub : (A.filter fun c => ∀ i, g i=c → i ∈ S) ⊆
      (A.filter fun c => ∀ i, i ≠ x → g i=c → i ∈ S) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, fun i _ hgi => hc.2 i hgi⟩
  have h2 : (A.filter fun c => ∀ i, i ≠ x → g i=c → i ∈ S).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro c1 c2 hc1 hc2
    by_contra hne
    rw [Finset.mem_filter] at hc1 hc2
    let F1 := Finset.univ.filter fun i => g i = c1
    let F2 := Finset.univ.filter fun i => g i = c2
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
    have hcard_union : (F1 ∪ F2).card = 2 * d := by
      rw [Finset.card_union_of_disjoint hdisj]
      have hF1 : F1.card = d := balanced c1
      have hF2 : F2.card = d := balanced c2
      omega
    have h_sub_S : (F1 ∪ F2).erase x ⊆ S := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
      rcases hi with ⟨hne_x, ⟨_, hg1⟩ | ⟨_, hg2⟩⟩
      · exact hc1.2 i hne_x hg1
      · exact hc2.2 i hne_x hg2
    have h_card_erase := Finset.card_le_card h_sub_S
    have h_pred := @Finset.pred_card_le_card_erase _ (F1 ∪ F2) x _
    omega
  exact ⟨le_trans (Finset.card_le_card h_sub) h2, h2⟩
