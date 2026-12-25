import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPairReserveBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_binary_label_reserve

Topic: fair_division   Node: 698ec017a85b

Provenance: helper lemma. Helper for mms_three_label_reserve, OP-4106 IN-2706. See state/campaigns/subadditive_half_mms/session7.md and branches.md. Compare the mixed targets of arXiv:2502.05141 and arXiv:2612.31277 §4.

Given two rows each with two disjoint classes indexed by Booleans and a monotone self-dual predicate on each class, one fixed choice of a class in each row can be served together with some class of every possible third row of three disjoint classes with monotone self-dual predicates. Serving them means three pairwise disjoint winning sets.
-/

theorem mms_binary_label_reserve {α : Type} [DecidableEq α]
    (A B : Bool → Finset α) (X Y : Bool → Finset α → Prop) :
    Disjoint (A false) (A true) → Disjoint (B false) (B true) →
    (∀ i, mms_self_dual (A i) (X i)) → (∀ j, mms_self_dual (B j) (Y j)) →
    ∃ i j, ∀ (D : Fin 3 → Finset α) (R : Fin 3 → Finset α → Prop),
      (Pairwise fun k l => Disjoint (D k) (D l)) → (∀ k, mms_self_dual (D k) (R k)) →
      ∃ k S T U, X i S ∧ Y j T ∧ R k U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U := by
  intro hA hB hX hY
  by_contra h
  push Not at h
  have pwA : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    revert hij
    cases i <;> cases j <;> simp [hA, hA.symm]
  have pwB : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    revert hij
    cases i <;> cases j <;> simp [hB, hB.symm]
  have hs : ∀ i, ∀ j ∈ (Finset.univ : Finset Bool), ∃ (D : Fin 3 → Finset α) (R : Fin 3 → Finset α → Prop),
      (Pairwise fun k l => Disjoint (D k) (D l)) ∧ (∀ k, mms_self_dual (D k) (R k)) ∧
      ¬ ∃ k S T U, X i S ∧ Y j T ∧ R k U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U := by
    intro i j _
    rcases h i j with ⟨D, R, hD1, hD2, hD3⟩
    refine ⟨D, R, hD1, hD2, ?_⟩
    rintro ⟨k, S, T, U, hS, hT, hU, hST, hSU, hTU⟩
    exact hD3 k S T U hS hT hU hST hSU hTU
  have bound := mms_pair_reserve_bound A B X Y (fun _ => Finset.univ) pwA pwB hX hY hs
  revert bound
  decide
