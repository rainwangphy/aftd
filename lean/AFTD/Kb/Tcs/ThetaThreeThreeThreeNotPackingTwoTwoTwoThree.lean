import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPackingColorable
import AFTD.Kb.Tcs.ThetaThreeThreeThree
import AFTD.Kb.Tcs.ThetaThreeThreeThreeNotPackingOneTwoThreeThree
import AFTD.Kb.Tcs.SimpleGraphIsPackingColoring

/-!
# theta_three_three_three_not_packing_two_two_two_three

Topic: graphs   Node: 10848dab976a

Provenance: helper lemma. arXiv:2612.28970 Proposition 5.2(i)

The theta graph θ(3,3,3) has no packing (2,2,2,3)-coloring.
-/

/-- The theta graph θ(3,3,3) has no packing (2,2,2,3)-coloring. -/
theorem theta_three_three_three_not_packing_two_two_two_three :
    ¬ simple_graph_is_packing_colorable theta_three_three_three ![2, 2, 2, 3] := by
  rintro ⟨c, hc⟩
  let S : Fin 4 → Finset (Fin 8) := fun i => Finset.univ.filter (fun v => c v = i)
  let P : Finset (Fin 8) := {0, 3, 5, 7}
  let Q : Finset (Fin 8) := {1, 2, 4, 6}
  have hsum : (S 0).card + (S 1).card + (S 2).card + (S 3).card = 8 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 8))) (t := (Finset.univ : Finset (Fin 4))) (f := c)
      (by intro x hx; simp)
    rw [Fin.sum_univ_four] at h
    simpa [S, Finset.card_univ, Fintype.card_fin] using h.symm
  have hpart : ∀ x : Fin 8, x ∈ P ∨ x ∈ Q := by
    intro x; fin_cases x <;> simp [P, Q]
  have hdisjPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hy
    fin_cases x <;> simp [P, Q] at hx hy
  have hS_le_two : ∀ i : Fin 4, i ≠ 3 → (S i).card ≤ 2 := by
    intro i hi
    have hs_i : (![2, 2, 2, 3] : Fin 4 → ℕ) i = 2 := by
      fin_cases i <;> simp_all
    have hPle : (S i ∩ P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have hca : c a = i := by simpa [S] using (Finset.mem_inter.mp ha).1
      have hcb : c b = i := by simpa [S] using (Finset.mem_inter.mp hb).1
      have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
      have hlt : (2 : ℕ∞) < theta_three_three_three.edist a b := by
        simpa [hca, hcb, hs_i] using hp
      have haP : a ∈ ({0, 3, 5, 7} : Finset (Fin 8)) := by
        simpa [P] using (Finset.mem_inter.mp ha).2
      have hbP : b ∈ ({0, 3, 5, 7} : Finset (Fin 8)) := by
        simpa [P] using (Finset.mem_inter.mp hb).2
      exact (not_lt_of_ge
        (theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_P a b haP hbP)) hlt
    have hQle : (S i ∩ Q).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have hca : c a = i := by simpa [S] using (Finset.mem_inter.mp ha).1
      have hcb : c b = i := by simpa [S] using (Finset.mem_inter.mp hb).1
      have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
      have hlt : (2 : ℕ∞) < theta_three_three_three.edist a b := by
        simpa [hca, hcb, hs_i] using hp
      have haQ : a ∈ ({1, 2, 4, 6} : Finset (Fin 8)) := by
        simpa [Q] using (Finset.mem_inter.mp ha).2
      have hbQ : b ∈ ({1, 2, 4, 6} : Finset (Fin 8)) := by
        simpa [Q] using (Finset.mem_inter.mp hb).2
      exact (not_lt_of_ge
        (theta_three_three_three_not_packing_one_two_three_three_edist_le_two_of_Q a b haQ hbQ)) hlt
    have hunion : S i = (S i ∩ P) ∪ (S i ∩ Q) := by
      ext x
      constructor
      · intro hx
        rcases hpart x with hxP | hxQ
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxP⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxQ⟩)
      · intro hx
        rcases Finset.mem_union.mp hx with hP | hQ
        · exact (Finset.mem_inter.mp hP).1
        · exact (Finset.mem_inter.mp hQ).1
    have hdisj : Disjoint (S i ∩ P) (S i ∩ Q) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact Finset.disjoint_left.mp hdisjPQ
        (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have hS0 : (S 0).card ≤ 2 := hS_le_two 0 (by decide)
  have hS1 : (S 1).card ≤ 2 := hS_le_two 1 (by decide)
  have hS2 : (S 2).card ≤ 2 := hS_le_two 2 (by decide)
  have hS3 : (S 3).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    have hca : c a = 3 := by simpa [S] using ha
    have hcb : c b = 3 := by simpa [S] using hb
    have hp := hc (u := a) (v := b) (by rw [hca, hcb]) hab
    have hlt : (3 : ℕ∞) < theta_three_three_three.edist a b := by
      simpa [hca, hcb] using hp
    exact (not_lt_of_ge
      (theta_three_three_three_not_packing_one_two_three_three_edist_le_three_all a b)) hlt
  omega
