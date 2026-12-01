import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# matroid_hidden_three_color_fixed_pair_lower

Topic: algorithms   Node: 723dca46a5a5

Provenance: helper lemma. Balanced supplied-anchor hidden-class restriction of OP-1998 (arXiv:2611.23624); experiment 46308.

For 3d rows colored with three colors exactly d times each, a fixed list of q row pairs that, for every balanced coloring, gives every row a paired row of different color must satisfy 2q≥3d². With all three anchors, the corresponding raw query excludes the two rows of a pair; such a query separates a positive input from deletion of one of its rows exactly when that pair has different colors. Thus this restricted nonadaptive pair-query strategy needs quadratically many tests in d.
-/

theorem matroid_hidden_three_color_fixed_pair_lower
    (d q : ℕ) (u v : Fin q → Fin (3*d))
    (cover : ∀ g : Fin (3*d) → Fin 3,
      (∀ c : Fin 3, (Finset.univ.filter fun x => g x=c).card=d) →
      ∀ x : Fin (3*d), ∃ i : Fin q,
        (u i=x ∧ g (u i) ≠ g (v i)) ∨ (v i=x ∧ g (u i) ≠ g (v i))) :
    3*d*d ≤ 2*q := by
  have hdeg (x : Fin (3*d)) :
      d ≤ (Finset.filter (fun i => u i = x) Finset.univ).card +
          (Finset.filter (fun i => v i = x) Finset.univ).card := by
    by_contra! h
    set B := ((Finset.filter (fun i => u i = x) Finset.univ).image v) ∪
             ((Finset.filter (fun i => v i = x) Finset.univ).image u)
    set A := insert x B
    have hB : B.card ≤ (Finset.filter (fun i => u i = x) Finset.univ).card +
                       (Finset.filter (fun i => v i = x) Finset.univ).card := by
      refine le_trans (Finset.card_union_le _ _) ?_
      exact add_le_add Finset.card_image_le Finset.card_image_le
    have hA : A.card ≤ d := by
      have := Finset.card_insert_le x B
      change (insert x B).card ≤ d
      omega
    have hcard_univ : Fintype.card (Fin (3*d)) = 3 * d := Fintype.card_fin (3*d)
    have hd_le : d - A.card ≤ (Aᶜ).card := by
      rw [Finset.card_compl, hcard_univ]
      omega
    obtain ⟨u₀, hu0_sub, hu0_card⟩ := Finset.exists_subset_card_eq hd_le
    set S₀ := A ∪ u₀
    have hS₀_card : S₀.card = d := by
      rw [Finset.card_union_of_disjoint, hu0_card]
      · omega
      · rw [Finset.disjoint_iff_ne]
        intro a ha b hb hab
        subst hab
        exact (Finset.mem_compl.mp (hu0_sub hb)) ha
    have hd2 : d ≤ (S₀ᶜ).card := by
      rw [Finset.card_compl, hS₀_card, hcard_univ]
      omega
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hd2
    set S₂ := S₀ᶜ \ S₁
    have hS₂_card : S₂.card = d := by
      rw [Finset.card_sdiff_of_subset hS₁_sub, Finset.card_compl, hS₀_card, hS₁_card, hcard_univ]
      omega
    have d01 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      exact (Finset.mem_compl.mp (hS₁_sub hb)) ha
    have d02 : Disjoint S₀ S₂ := by
      rw [Finset.disjoint_iff_ne]
      intro a ha b hb hab
      subst hab
      have := (Finset.mem_sdiff.mp hb).1
      exact (Finset.mem_compl.mp this) ha
    have d12 : Disjoint S₁ S₂ := disjoint_sdiff_self_right
    have huniv : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hy0 : y ∈ S₀
      · left; left; exact hy0
      · by_cases hy1 : y ∈ S₁
        · left; right; exact hy1
        · right
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hy0, hy1⟩
    set g : Fin (3*d) → Fin 3 := fun y => if y ∈ S₀ then 0 else if y ∈ S₁ then 1 else 2
    have hg : ∀ c : Fin 3, (Finset.univ.filter (fun y => g y = c)).card = d := by
      intro c
      have h0 : (Finset.univ.filter (fun y => g y = 0)) = S₀ := by
        ext y
        simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · simp [h1]
        · simp [h1]
        · simp [h1]
      have h1 : (Finset.univ.filter (fun y => g y = 1)) = S₁ := by
        ext y
        simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · simp only [Fin.zero_ne_one, false_iff]
          intro hy
          exact (Finset.disjoint_iff_ne.mp d01) y h1 y hy rfl
        · simp [h2]
        · simp [h2]
      have h2 : (Finset.univ.filter (fun y => g y = 2)) = S₂ := by
        ext y
        simp only [g, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h1 h2
        · simp only [Fin.reduceEq, false_iff]
          intro hy
          exact (Finset.disjoint_iff_ne.mp d02) y h1 y hy rfl
        · simp only [Fin.reduceEq, false_iff]
          intro hy
          exact (Finset.disjoint_iff_ne.mp d12) y h2 y hy rfl
        · have hu : y ∈ Finset.univ := Finset.mem_univ y
          rw [← huniv] at hu
          simp only [Finset.mem_union] at hu
          rcases hu with (hy | hy) | hy
          · contradiction
          · contradiction
          · simp [hy]
      fin_cases c
      · rw [show (fun i : Fin 3 => i) ⟨0, by omega⟩ = 0 by rfl, h0, hS₀_card]
      · rw [show (fun i : Fin 3 => i) ⟨1, by omega⟩ = 1 by rfl, h1, hS₁_card]
      · rw [show (fun i : Fin 3 => i) ⟨2, by omega⟩ = 2 by rfl, h2, hS₂_card]
    obtain ⟨i, hi⟩ := cover g hg x
    have hx_in : x ∈ S₀ := by
      have : x ∈ A := Finset.mem_insert_self x B
      exact Finset.subset_union_left this
    have gx_eq : g x = 0 := by
      dsimp [g]
      simp [hx_in]
    rcases hi with ⟨hux, hne⟩ | ⟨hvx, hne⟩
    · have hvi_in : v i ∈ S₀ := by
        have : v i ∈ B := by
          refine Finset.mem_union_left _ ?_
          apply Finset.mem_image_of_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hux⟩
        have : v i ∈ A := Finset.mem_insert_of_mem this
        exact Finset.subset_union_left this
      have gvi_eq : g (v i) = 0 := by
        dsimp [g]
        simp [hvi_in]
      rw [hux, gx_eq, gvi_eq] at hne
      exact hne rfl
    · have hui_in : u i ∈ S₀ := by
        have : u i ∈ B := by
          refine Finset.mem_union_right _ ?_
          apply Finset.mem_image_of_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvx⟩
        have : u i ∈ A := Finset.mem_insert_of_mem this
        exact Finset.subset_union_left this
      have gui_eq : g (u i) = 0 := by
        dsimp [g]
        simp [hui_in]
      rw [hvx, gx_eq, gui_eq] at hne
      exact hne rfl
  have hsum : ∑ x : Fin (3*d), d ≤
      ∑ x : Fin (3*d), ((Finset.filter (fun i => u i = x) Finset.univ).card +
                        (Finset.filter (fun i => v i = x) Finset.univ).card) :=
    Finset.sum_le_sum (fun x _ => hdeg x)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [Finset.sum_add_distrib] at hsum
  have hu := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin q)) (Finset.univ : Finset (Fin (3*d))) u
  have hv := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin q)) (Finset.univ : Finset (Fin (3*d))) v
  simp only [Finset.mem_univ] at hu hv
  rw [Finset.filter_true] at hu hv
  rw [hu, hv, Finset.card_univ, Fintype.card_fin] at hsum
  linarith
