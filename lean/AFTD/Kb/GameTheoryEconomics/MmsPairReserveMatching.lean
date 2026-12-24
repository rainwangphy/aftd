import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPrescribedTwoExtension
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_pair_reserve_matching

Topic: fair_division   Node: 6d3aa20ffc79

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/pivot.md, experiments 76652,76658. Extends the (4,3,1) case of arXiv:2502.05141 Theorem 3. Compare arXiv:2612.31277 §4.Two-row consequence for the robust label approach.

There are three prescribed monotone self-dual rules X,Y,Z on classes A,B,C respectively on a finite type of goods. The classes B and C are disjoint. Two additional rows have four and five internally disjoint classes respectively with monotone self-dual rules U i and V j. Then there are three pairwise disjoint finite sets winning either for X,Y and some U i respectively or for X,Z and some V j respectively.
-/

theorem mms_pair_reserve_matching {α : Type} [DecidableEq α] [Fintype α]
    (A B C : Finset α) (X Y Z : Finset α → Prop)
    (D : Fin 4 → Finset α) (E : Fin 5 → Finset α)
    (U : Fin 4 → Finset α → Prop) (V : Fin 5 → Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → mms_self_dual C Z → Disjoint B C →
    (Pairwise fun i j => Disjoint (D i) (D j)) → (Pairwise fun i j => Disjoint (E i) (E j)) →
    (∀ i, mms_self_dual (D i) (U i)) → (∀ i, mms_self_dual (E i) (V i)) →
    (∃ i S T L, X S ∧ Y T ∧ U i L ∧ Disjoint S T ∧ Disjoint S L ∧ Disjoint T L) ∨
    (∃ i S T L, X S ∧ Z T ∧ V i L ∧ Disjoint S T ∧ Disjoint S L ∧ Disjoint T L) := by
  intro hX hY hZ hBC hD hE hU hV
  have hpw : Pairwise fun (i j : Fin 2) => Disjoint (![B, C] i) (![B, C] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · simpa using hBC
    · simpa using hBC.symm
    · contradiction
  have hsd : ∀ i : Fin 2, mms_self_dual (![B, C] i) (![Y, Z] i) := by
    intro i
    fin_cases i
    · simpa using hY
    · simpa using hZ
  have hex := mms_prescribed_two_extension 2 4 5 (by decide) (by decide) (by decide)
    ![B, C] D E ![Y, Z] U V hpw hD hE hsd hU hV
  rcases hex with ⟨a, b, S, T, P, hUa, hVb, hST, hP, hP_pw⟩
  have hY_P0 : Y (P 0) := by
    have := (hP 0).1
    simpa using this
  have hZ_P1 : Z (P 1) := by
    have := (hP 1).1
    simpa using this
  have hP0_ST := (hP 0).2
  have hP1_ST := (hP 1).2
  rw [Finset.disjoint_union_right] at hP0_ST hP1_ST
  have hP0_P1 : Disjoint (P 0) (P 1) := hP_pw (by decide)
  set K1 := P 0 ∪ S
  set K2 := P 1 ∪ T
  have hK_disj : Disjoint K1 K2 := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hP0_P1, hP0_ST.2⟩, ⟨hP1_ST.1.symm, hST⟩⟩
  have hnot_both : ¬ (X K1 ∧ X K2) := by
    rintro ⟨h1, h2⟩
    have h2' : X (A ∩ K2) := (mms_self_dual_local hX K2).mpr h2
    have hsub : A ∩ K2 ⊆ A \ K1 := by
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [Finset.mem_sdiff]
      refine ⟨hx.1, ?_⟩
      intro hxK1
      exact Finset.disjoint_left.mp hK_disj hxK1 hx.2
    have hwin : X (A \ K1) := hX.1 (A ∩ K2) (A \ K1) hsub h2'
    have hnot : ¬ X (A \ K1) := (hX.2 K1).mp h1
    exact hnot hwin
  by_cases hX1 : X K1
  · right
    have hnX2 : ¬ X K2 := fun hX2 => hnot_both ⟨hX1, hX2⟩
    have hX_win : X (A \ K2) := not_not.mp ((hX.2 K2).not.mp hnX2)
    refine ⟨b, A \ K2, P 1, T, hX_win, hZ_P1, hVb, ?_, ?_, hP1_ST.2⟩
    · rw [Finset.disjoint_left]
      intro x hx hxP1
      rw [Finset.mem_sdiff] at hx
      exact hx.2 (Finset.mem_union_left T hxP1)
    · rw [Finset.disjoint_left]
      intro x hx hxT
      rw [Finset.mem_sdiff] at hx
      exact hx.2 (Finset.mem_union_right (P 1) hxT)
  · left
    have hX_win : X (A \ K1) := not_not.mp ((hX.2 K1).not.mp hX1)
    refine ⟨a, A \ K1, P 0, S, hX_win, hY_P0, hUa, ?_, ?_, hP0_ST.1⟩
    · rw [Finset.disjoint_left]
      intro x hx hxP0
      rw [Finset.mem_sdiff] at hx
      exact hx.2 (Finset.mem_union_left S hxP0)
    · rw [Finset.disjoint_left]
      intro x hx hxS
      rw [Finset.mem_sdiff] at hx
      exact hx.2 (Finset.mem_union_right (P 0) hxS)
