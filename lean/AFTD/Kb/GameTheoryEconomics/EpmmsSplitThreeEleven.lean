import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsHighRequiresNine
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitNoOpposite
import AFTD.Kb.GameTheoryEconomics.EpmmsObstructingTriple
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.ExactEpmmsOfSplitChoice
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# epmms_split_three_eleven

Topic: fair_division   Node: 866985818273

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

With at most eleven goods and any number of voters with nonnegative additive valuations, three served voters obey split choice. If each currently holds an accepted bundle and one outside voter holds all remaining goods, split the outside bundle together with one of the three served bundles arbitrarily. At least one piece can become the entire outside bundle with all three voters served by acceptable bundles, leaving all other slots empty. This concerns compatibility across two deletions, a sufficient step in the insertion approach to OP-3130.
-/

set_option maxHeartbeats 2000000
open E3130 E3130.Spare E3130.Remain E3130.Obstacle Finset
namespace E3130.Obstacle
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ}
  {P Q R A B C X Y Z U V : Goods m} {k : Fin 4}

lemma hardAt.middle (h : hardAt u k P Q C Y) (hu : ∀ k g, 0 ≤ u k g)
    (qp : worth (u k) Q ≤ worth (u k) P) : 3 ≤ Y.card := by
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  have pc := valueTop hu e k h.1.ab.bc.ab h.2.2.1 h.2.1 h.2.2.2.1
  let x := tab (0 : Fin 4) 1 2 3 C P Q Y
  let F : Finset (Fin 4) := {2,3}
  obtain ⟨y,hy,fy,ty,sat⟩ := epmms_minimum_squares_divider (u k) (hu k) x
    (e.tabPart h.1.bc.ab) F (worth (u k) P) (by
      intro j hj
      fin_cases j
      · simpa [x,tab] using pc
      · simp [x,tab]
      · simp [F] at hj
      · simp [F] at hj)
  have y2 : y 2 = Q := by rw [fy 2 (by decide)]; simp [x,tab]
  have y3 : y 3 = Y := by rw [fy 3 (by decide)]; simp [x,tab]
  have eq := fourOfTab hy e (by intro j; fin_cases j <;> simp)
  rw [y2,y3] at eq
  have kept : y 0 ∪ y 1 = C ∪ P := by
    ext g
    have j := eq g
    have l := h.1 g
    simp only [mem_union]
    grind
  have missing : ∃ j, j ∉ F ∧ ¬takes u k (y j) := by
    by_contra! all
    exact h.2.2.2.2.1 ⟨y 0,y 1,hy.1 _ _ (by decide),kept,all _ (by decide),all _ (by decide)⟩
  obtain ⟨j,jf,no⟩ := missing
  have only (l : Fin 4) (bad : ¬ok (u k) (y j) (y l)) : l = 3 := by
    by_cases lf : l ∈ F
    · have z : l = 2 ∨ l = 3 := by simpa [F] using lf
      rcases z with rfl|rfl
      · exfalso
        apply bad
        apply epmms_ok_of_value _ _ _ _ (hy.1 _ _ (by intro eq; subst j; exact jf (by decide)))
        rw [y2]
        exact qp.trans (ty j jf)
      rfl
    exact (bad (sat j jf l lf)).elim
  obtain ⟨b,c,blocker⟩ := epmms_obstructing_triple u k (hu k) y hy j no (by
    intro l bad
    rw [only l bad,y3]
    exact h.2.2.2.1)
  have bb := only b blocker.2.2.2.2.2.2.1
  have sz := blocker.2.2.2.1
  rwa [bb,y3] at sz

lemma highSize (hu : ∀ k g, 0 ≤ u k g) (d : highFailure u k A B X Y) : 12 ≤ m := by
  have big := epmms_high_requires_nine u hu k A B X Y d
  obtain ⟨h,_,_,_,_,_,⟨P,Q,C,t⟩,_⟩ := d
  have mid : 3 ≤ Y.card := by
    rcases le_total (worth (u k) P) (worth (u k) Q) with s|s
    · exact t.flip.middle hu s
    exact t.middle hu s
  have dj : Disjoint (A ∪ B ∪ X) Y := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨h.cd.bc.dj,h.ab.cd.bc.dj⟩,h.bc.ab.cd.bc.dj⟩
  have n := card_le_univ (A ∪ B ∪ X ∪ Y)
  rw [card_union_of_disjoint dj,Fintype.card_fin] at n
  omega

end E3130.Obstacle

theorem epmms_split_three_eleven {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (hm : m ≤ 11) (S : Finset (Fin n)) (sz : S.card = 3)
    (i : Fin n) (ni : i ∉ S) (x : Fin n → Goods m) (hx : pack u S i x)
    (j : Fin n) (js : j ∈ S) (D : Goods m) (ds : D ⊆ x i ∪ x j) :
    free u S i D ∨ free u S i ((x i ∪ x j) \ D) := by
  apply epmms_split_three_dichotomy u hu _ S sz i ni x hx j js D ds
  rintro rfl ⟨k,A,B,X,Y,h|h⟩
  · exact epmms_split_no_opposite u hu k A B X Y h
  have h12 := highSize hu h
  omega
