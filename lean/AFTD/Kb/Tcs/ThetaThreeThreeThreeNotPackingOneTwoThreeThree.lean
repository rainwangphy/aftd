import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPackingColorable
import AFTD.Kb.Tcs.ThetaThreeThreeThree
import AFTD.Kb.Tcs.SimpleGraphIsPackingColoring

/-!
# theta_three_three_three_not_packing_one_two_three_three

Topic: graphs   Node: 64c990f7b0b9

Provenance: helper lemma. arXiv:2612.28970 Proposition 5.2(i)

The theta graph θ(3,3,3) has no packing (1,2,3,3)-coloring.
-/

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common
    {u v w : Fin 8} (hu : theta_three_three_three.Adj u w)
    (hv : theta_three_three_three.Adj v w) :
    theta_three_three_three.edist u v ≤ 2 := by
  calc
    theta_three_three_three.edist u v
        ≤ theta_three_three_three.edist u w + theta_three_three_three.edist w v :=
      theta_three_three_three.edist_triangle
    _ = (1 : ℕ∞) + 1 := by
      rw [show theta_three_three_three.edist u w = 1 from
        (theta_three_three_three.edist_eq_one_iff_adj).2 hu]
      rw [show theta_three_three_three.edist w v = 1 from
        (theta_three_three_three.edist_eq_one_iff_adj).2 hv.symm]
    _ = 2 := by norm_num

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_three_of_adj
    {u v : Fin 8} (h : theta_three_three_three.Adj u v) :
    theta_three_three_three.edist u v ≤ 3 := by
  have h1 : theta_three_three_three.edist u v = 1 :=
    (theta_three_three_three.edist_eq_one_iff_adj).2 h
  rw [h1]
  norm_num

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_three
    {u a b v : Fin 8}
    (hu : theta_three_three_three.Adj u a)
    (hab : theta_three_three_three.Adj a b)
    (hbv : theta_three_three_three.Adj b v) :
    theta_three_three_three.edist u v ≤ 3 := by
  have h1 : theta_three_three_three.edist u a ≤ 1 := by
    simp [theta_three_three_three.edist_eq_one_iff_adj.mpr hu]
  have h2 : theta_three_three_three.edist a b ≤ 1 := by
    simp [theta_three_three_three.edist_eq_one_iff_adj.mpr hab]
  have h3 : theta_three_three_three.edist b v ≤ 1 := by
    simp [theta_three_three_three.edist_eq_one_iff_adj.mpr hbv]
  calc
    theta_three_three_three.edist u v
        ≤ theta_three_three_three.edist u a + theta_three_three_three.edist a v :=
      theta_three_three_three.edist_triangle
    _ ≤ theta_three_three_three.edist u a +
          (theta_three_three_three.edist a b + theta_three_three_three.edist b v) := by
      gcongr
      exact theta_three_three_three.edist_triangle
    _ ≤ (1 : ℕ∞) + (1 + 1) := by gcongr
    _ = 3 := by norm_num

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_P
    (u v : Fin 8) (hu : u ∈ ({0,3,5,7} : Finset (Fin 8)))
    (hv : v ∈ ({0,3,5,7} : Finset (Fin 8))) :
    theta_three_three_three.edist u v ≤ 2 := by
  fin_cases u <;> fin_cases v <;> simp_all
  all_goals
    first
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 1);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 2);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 4);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 6);
        all_goals simp [theta_three_three_three]; done)

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_Q
    (u v : Fin 8) (hu : u ∈ ({1,2,4,6} : Finset (Fin 8)))
    (hv : v ∈ ({1,2,4,6} : Finset (Fin 8))) :
    theta_three_three_three.edist u v ≤ 2 := by
  fin_cases u <;> fin_cases v <;> simp_all
  all_goals
    first
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 0);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 3);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 5);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_common (w := 7);
        all_goals simp [theta_three_three_three]; done)

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_three_of_PQ
    (u v : Fin 8) (hu : u ∈ ({0,3,5,7} : Finset (Fin 8)))
    (hv : v ∈ ({1,2,4,6} : Finset (Fin 8))) :
    theta_three_three_three.edist u v ≤ 3 := by
  fin_cases u <;> fin_cases v <;> simp_all
  all_goals
    first
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_three_of_adj;
        simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_three (a := 2) (b := 3);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_three (a := 1) (b := 3);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_three (a := 1) (b := 5);
        all_goals simp [theta_three_three_three]; done)
    | (apply theta_three_three_three_not_packing_one_two_three_three_edist_le_three (a := 1) (b := 7);
        all_goals simp [theta_three_three_three]; done)

lemma theta_three_three_three_not_packing_one_two_three_three_edist_le_three_all
    (u v : Fin 8) :
    theta_three_three_three.edist u v ≤ 3 := by
  have hu : u ∈ ({0,3,5,7} : Finset (Fin 8)) ∨ u ∈ ({1,2,4,6} : Finset (Fin 8)) := by
    fin_cases u <;> simp
  have hv : v ∈ ({0,3,5,7} : Finset (Fin 8)) ∨ v ∈ ({1,2,4,6} : Finset (Fin 8)) := by
    fin_cases v <;> simp
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact (theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_P u v hu hv).trans (by norm_num)
  · exact theta_three_three_three_not_packing_one_two_three_three_edist_le_three_of_PQ u v hu hv
  · rw [theta_three_three_three.edist_comm]
    exact theta_three_three_three_not_packing_one_two_three_three_edist_le_three_of_PQ v u hv hu
  · exact (theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_Q u v hu hv).trans (by norm_num)

lemma theta_three_three_three_not_packing_one_two_three_three_pairs_card_le_three
    (S : Finset (Fin 8))
    (hsub : ∀ x ∈ S, x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7)
    (h23 : ¬ ((2 : Fin 8) ∈ S ∧ (3 : Fin 8) ∈ S))
    (h45 : ¬ ((4 : Fin 8) ∈ S ∧ (5 : Fin 8) ∈ S))
    (h67 : ¬ ((6 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S)) : S.card ≤ 3 := by
  let f : Fin 8 → Fin 3 := ![0,0,0,0,1,1,2,2]
  calc
    S.card ≤ (Finset.univ : Finset (Fin 3)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        simp
      · intro x hx y hy hxy
        have hx' := hsub x hx
        have hy' := hsub y hy
        fin_cases x <;> fin_cases y <;> simp_all [f]
    _ = 3 := by simp

lemma theta_three_three_three_not_packing_one_two_three_three_indep_card_ge_four
    (S : Finset (Fin 8)) (hcard : 4 ≤ S.card)
    (hind : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ theta_three_three_three.Adj a b) :
    S = ({0,3,5,7} : Finset (Fin 8)) ∨ S = ({1,2,4,6} : Finset (Fin 8)) := by
  by_cases h0 : (0 : Fin 8) ∈ S
  · have h2 : (2 : Fin 8) ∉ S := by
      intro h
      exact (hind 0 h0 2 h (by decide)) (by simp [theta_three_three_three])
    have h4 : (4 : Fin 8) ∉ S := by
      intro h
      exact (hind 0 h0 4 h (by decide)) (by simp [theta_three_three_three])
    have h6 : (6 : Fin 8) ∉ S := by
      intro h
      exact (hind 0 h0 6 h (by decide)) (by simp [theta_three_three_three])
    by_cases h1 : (1 : Fin 8) ∈ S
    · have h3 : (3 : Fin 8) ∉ S := by
        intro h
        exact (hind 1 h1 3 h (by decide)) (by simp [theta_three_three_three])
      have h5 : (5 : Fin 8) ∉ S := by
        intro h
        exact (hind 1 h1 5 h (by decide)) (by simp [theta_three_three_three])
      have h7 : (7 : Fin 8) ∉ S := by
        intro h
        exact (hind 1 h1 7 h (by decide)) (by simp [theta_three_three_three])
      have hsub : S ⊆ ({0,1} : Finset (Fin 8)) := by
        intro x hx
        fin_cases x <;> simp_all
      have : S.card ≤ 2 := by
        calc
          S.card ≤ ({0,1} : Finset (Fin 8)).card := Finset.card_le_card hsub
          _ = 2 := by decide
      omega
    · have hsub : S ⊆ ({0,3,5,7} : Finset (Fin 8)) := by
        intro x hx
        fin_cases x <;> simp_all
      left
      apply Finset.eq_of_subset_of_card_le hsub
      simpa using hcard
  · by_cases h1 : (1 : Fin 8) ∈ S
    · have h3 : (3 : Fin 8) ∉ S := by
        intro h
        exact (hind 1 h1 3 h (by decide)) (by simp [theta_three_three_three])
      have h5 : (5 : Fin 8) ∉ S := by
        intro h
        exact (hind 1 h1 5 h (by decide)) (by simp [theta_three_three_three])
      have h7 : (7 : Fin 8) ∉ S := by
        intro h
        exact (hind 1 h1 7 h (by decide)) (by simp [theta_three_three_three])
      have hsub : S ⊆ ({1,2,4,6} : Finset (Fin 8)) := by
        intro x hx
        fin_cases x <;> simp_all
      right
      apply Finset.eq_of_subset_of_card_le hsub
      simpa using hcard
    · have hsub : ∀ x ∈ S, x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
        intro x hx
        fin_cases x <;> simp_all
      have h23 : ¬ ((2 : Fin 8) ∈ S ∧ (3 : Fin 8) ∈ S) := by
        rintro ⟨ha, hb⟩
        exact (hind 2 ha 3 hb (by decide)) (by simp [theta_three_three_three])
      have h45 : ¬ ((4 : Fin 8) ∈ S ∧ (5 : Fin 8) ∈ S) := by
        rintro ⟨ha, hb⟩
        exact (hind 4 ha 5 hb (by decide)) (by simp [theta_three_three_three])
      have h67 : ¬ ((6 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S) := by
        rintro ⟨ha, hb⟩
        exact (hind 6 ha 7 hb (by decide)) (by simp [theta_three_three_three])
      have : S.card ≤ 3 :=
        theta_three_three_three_not_packing_one_two_three_three_pairs_card_le_three S hsub h23 h45 h67
      omega

/-- The theta graph θ(3,3,3) has no packing (1,2,3,3)-coloring. -/
theorem theta_three_three_three_not_packing_one_two_three_three :
    ¬ simple_graph_is_packing_colorable theta_three_three_three ![1, 2, 3, 3] := by
  rintro ⟨c, hc⟩
  let S : Fin 4 → Finset (Fin 8) := fun i => Finset.univ.filter (fun v => c v = i)
  have hsum : (S 0).card + (S 1).card + (S 2).card + (S 3).card = 8 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 8))) (t := (Finset.univ : Finset (Fin 4))) (f := c)
      (by intro x hx; simp)
    rw [Fin.sum_univ_four] at h
    simpa [S, Finset.card_univ, Fintype.card_fin] using h.symm
  have hS2 : (S 2).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hca : c a = 2 := by simpa [S] using ha
    have hcb : c b = 2 := by simpa [S] using hb
    have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
    have hlt : (3 : ℕ∞) < theta_three_three_three.edist a b := by
      simpa [hca] using hp
    exact (not_lt_of_ge (theta_three_three_three_not_packing_one_two_three_three_edist_le_three_all a b)) hlt
  have hS3 : (S 3).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hca : c a = 3 := by simpa [S] using ha
    have hcb : c b = 3 := by simpa [S] using hb
    have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
    have hlt : (3 : ℕ∞) < theta_three_three_three.edist a b := by
      simpa [hca] using hp
    exact (not_lt_of_ge (theta_three_three_three_not_packing_one_two_three_three_edist_le_three_all a b)) hlt
  have hS0_ind : ∀ a ∈ S 0, ∀ b ∈ S 0, a ≠ b →
      ¬ theta_three_three_three.Adj a b := by
    intro a ha b hb hab hadj
    have hca : c a = 0 := by simpa [S] using ha
    have hcb : c b = 0 := by simpa [S] using hb
    have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
    have hlt : (1 : ℕ∞) < theta_three_three_three.edist a b := by
      simpa [hca] using hp
    have hed : theta_three_three_three.edist a b = 1 :=
      (theta_three_three_three.edist_eq_one_iff_adj).2 hadj
    rw [hed] at hlt
    norm_num at hlt
  have h_one_P_le_one : ∀ T : Finset (Fin 8),
      T ⊆ ({0,3,5,7} : Finset (Fin 8)) →
      (∀ x ∈ T, c x = 1) → T.card ≤ 1 := by
    intro T hsub hcolor
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hca := hcolor a ha
    have hcb := hcolor b hb
    have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
    have hlt : (2 : ℕ∞) < theta_three_three_three.edist a b := by
      simpa [hca] using hp
    have hle := theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_P a b (hsub ha) (hsub hb)
    exact (not_lt_of_ge hle) hlt
  have h_one_Q_le_one : ∀ T : Finset (Fin 8),
      T ⊆ ({1,2,4,6} : Finset (Fin 8)) →
      (∀ x ∈ T, c x = 1) → T.card ≤ 1 := by
    intro T hsub hcolor
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hca := hcolor a ha
    have hcb := hcolor b hb
    have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
    have hlt : (2 : ℕ∞) < theta_three_three_three.edist a b := by
      simpa [hca] using hp
    have hle := theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_Q a b (hsub ha) (hsub hb)
    exact (not_lt_of_ge hle) hlt
  have hS1P : (S 1 ∩ ({0,3,5,7} : Finset (Fin 8))).card ≤ 1 := by
    apply h_one_P_le_one
    · intro x hx; exact (Finset.mem_inter.mp hx).2
    · intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      simpa [S] using hx1
  have hS1Q : (S 1 ∩ ({1,2,4,6} : Finset (Fin 8))).card ≤ 1 := by
    apply h_one_Q_le_one
    · intro x hx; exact (Finset.mem_inter.mp hx).2
    · intro x hx
      have hx1 := (Finset.mem_inter.mp hx).1
      simpa [S] using hx1
  have hS1_union : S 1 = (S 1 ∩ ({0,3,5,7} : Finset (Fin 8))) ∪
      (S 1 ∩ ({1,2,4,6} : Finset (Fin 8))) := by
    ext x
    constructor
    · intro hx
      have hpart : x ∈ ({0,3,5,7} : Finset (Fin 8)) ∨
          x ∈ ({1,2,4,6} : Finset (Fin 8)) := by
        fin_cases x <;> simp
      rcases hpart with hP | hQ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hQ⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hP | hQ
      · exact (Finset.mem_inter.mp hP).1
      · exact (Finset.mem_inter.mp hQ).1
  have hS1_disj : Disjoint (S 1 ∩ ({0,3,5,7} : Finset (Fin 8)))
      (S 1 ∩ ({1,2,4,6} : Finset (Fin 8))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxP : x ∈ ({0,3,5,7} : Finset (Fin 8)) := (Finset.mem_inter.mp hx).2
    have hyQ : x ∈ ({1,2,4,6} : Finset (Fin 8)) := (Finset.mem_inter.mp hy).2
    fin_cases x <;> simp at hxP hyQ
  have hS1 : (S 1).card ≤ 2 := by
    rw [hS1_union, Finset.card_union_of_disjoint hS1_disj]
    omega
  have hS0_ge : 4 ≤ (S 0).card := by
    omega
  have hS0_class :=
    theta_three_three_three_not_packing_one_two_three_three_indep_card_ge_four (S 0) hS0_ge hS0_ind
  have h_all_parts : ∀ x : Fin 8, x ∈ ({0,3,5,7} : Finset (Fin 8)) ∨
      x ∈ ({1,2,4,6} : Finset (Fin 8)) := by
    intro x; fin_cases x <;> simp
  rcases hS0_class with hS0P | hS0Q
  · have hS1_sub_Q : S 1 ⊆ ({1,2,4,6} : Finset (Fin 8)) := by
      intro x hx
      have hx_not_S0 : x ∉ S 0 := by
        intro hx0
        have h1 : c x = 1 := by simpa [S] using hx
        have h0 : c x = 0 := by simpa [S] using hx0
        rw [h1] at h0
        norm_num at h0
      have hx_not_P : x ∉ ({0,3,5,7} : Finset (Fin 8)) := by
        intro hxP
        apply hx_not_S0
        rw [hS0P]
        exact hxP
      rcases h_all_parts x with hP | hQ
      · exact (hx_not_P hP).elim
      · exact hQ
    have h1le : (S 1).card ≤ 1 :=
      h_one_Q_le_one (S 1) hS1_sub_Q (by intro x hx; simpa [S] using hx)
    have hS0card : (S 0).card = 4 := by
      rw [hS0P]
      decide
    omega
  · have hS1_sub_P : S 1 ⊆ ({0,3,5,7} : Finset (Fin 8)) := by
      intro x hx
      have hx_not_S0 : x ∉ S 0 := by
        intro hx0
        have h1 : c x = 1 := by simpa [S] using hx
        have h0 : c x = 0 := by simpa [S] using hx0
        rw [h1] at h0
        norm_num at h0
      have hx_not_Q : x ∉ ({1,2,4,6} : Finset (Fin 8)) := by
        intro hxQ
        apply hx_not_S0
        rw [hS0Q]
        exact hxQ
      rcases h_all_parts x with hP | hQ
      · exact hP
      · exact (hx_not_Q hQ).elim
    have h1le : (S 1).card ≤ 1 :=
      h_one_P_le_one (S 1) hS1_sub_P (by intro x hx; simpa [S] using hx)
    have hS0card : (S 0).card = 4 := by
      rw [hS0Q]
      decide
    omega
