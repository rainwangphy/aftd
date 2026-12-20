import AFTD.Prelude
import AFTD.Kb.Tcs.TwinWidthContraction
import AFTD.Kb.Tcs.TwinWidthRedNeighbors
import AFTD.Kb.Tcs.IsCliqueAggregator
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# twin_width_complete_clique_aggregator

Topic: algorithms   Node: c4f7d183bcf7

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Complete graph case of the contraction and aggregation definitions.

For every n and real ε ≥ 0 the complete graph on Fin n admits the contraction sequence of width zero with stage i labels x ↦ max i x. The list consisting only of its full vertex set is an ε-aggregator.
-/

theorem twin_width_complete_clique_aggregator (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    twin_width_contraction (⊤ : SimpleGraph (Fin n)) (fun i x => max i x) 0 ∧
    is_clique_aggregator (⊤ : SimpleGraph (Fin n)) ε [Finset.univ] := by
  classical
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro i
      have e : Finset.univ.image (fun x => max i x) = Finset.Ici i := by
        ext x
        simp only [Finset.mem_image, Finset.mem_Ici, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y,hy⟩ => hy ▸ le_max_left _ _,fun h => ⟨x,max_eq_right h⟩⟩
      rw [e, Fin.card_Ici]
    · intro i j hij x y h
      change max i x = max i y at h
      simpa only [← max_assoc, max_eq_left hij] using congrArg (max j) h
    · intro i a
      suffices twin_width_red_neighbors ⊤ (fun x => max i x) a = ∅ by simp [this]
      apply Finset.eq_empty_of_forall_notMem
      intro b hb
      simp only [twin_width_red_neighbors,Finset.mem_filter] at hb
      obtain ⟨_,hne,_,x,y,hx,hy,h⟩ := hb
      have he := not_not.mp (mt (SimpleGraph.top_adj x y).mpr h)
      subst y
      exact hne (hy.symm.trans hx)
  · suffices ∀ G : SimpleGraph (Fin n), (∀ x y, G.Adj x y ↔ x ≠ y) →
        is_clique_aggregator G ε [Finset.univ] by exact this ⊤ SimpleGraph.top_adj
    intro G hG
    constructor
    · intro S hS
      simp only [List.mem_singleton] at hS
      subst S
      by_cases hn : n = 0
      · subst n
        simp
      have he (x : Fin n) :
          ((Finset.univ : Finset (Fin n)).filter (G.Adj x)).card = n-1 := by
        have h : (Finset.univ.filter (G.Adj x)) = Finset.univ.erase x := by
          ext y
          simp [hG, ne_comm]
        simp only [h,Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ,Fintype.card_fin]
      simp_rw [he]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      have a : (0:ℝ) ≤ n-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
      nlinarith [mul_nonneg (mul_nonneg hε (Nat.cast_nonneg n)) a]
    · exact fun K _ => ⟨Finset.univ,List.mem_singleton_self _,Finset.subset_univ _⟩
