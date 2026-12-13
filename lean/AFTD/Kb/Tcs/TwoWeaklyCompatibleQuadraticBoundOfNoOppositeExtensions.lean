import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitProjectionWithMarker
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_weakly_compatible_quadratic_bound_of_no_opposite_extensions

Topic: combinatorics   Node: a83781eac186

Provenance: helper lemma. Induction step for two_weakly_compatible_split_system_quadratic_bound (OP-2807), using the partition estimate in two_weakly_compatible_split_crossing_bound.

Assume an absolute quadratic bound K n² for every 2-weakly compatible family of sides on n ≥ 1 labels, allowing both orientations, whenever there is no partition into two blocks of size at least 20 with three one-label extensions of each block present as split sides. Then every normalized 2-weakly compatible family on n+1 labels has at most (K+130)(n+1)² members.
-/

theorem two_weakly_compatible_quadratic_bound_of_no_opposite_extensions (K : ℕ)
    (hbase : ∀ (n : ℕ) (S : Finset (Finset (Fin n))), 1 ≤ n →
      split_sides_two_weakly_compatible S →
      (∀ A P Q : Finset (Fin n), 20 ≤ A.card → 20 ≤ Aᶜ.card →
         P.card = 3 → Q.card = 3 → Disjoint A P → Disjoint Aᶜ Q →
         (∀ x ∈ P, insert x A ∈ S ∨ (insert x A)ᶜ ∈ S) →
         (∀ y ∈ Q, insert y Aᶜ ∈ S ∨ (insert y Aᶜ)ᶜ ∈ S) → False) →
      S.card ≤ K * n^2) :
    ∀ (n : ℕ) (S : Finset (Finset (Fin (n + 1)))),
      (∀ B ∈ S, (0 : Fin (n + 1)) ∉ B) →
      split_sides_two_weakly_compatible S → S.card ≤ (K + 130) * (n + 1)^2 := by
  have key : ∀ m : ℕ, 1 ≤ m → ∀ S : Finset (Finset (Fin m)),
      split_sides_two_weakly_compatible S → S.card ≤ (K + 130) * m^2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm S hS
      by_cases hpart : ∃ A P Q : Finset (Fin m),
          20 ≤ A.card ∧ 20 ≤ Aᶜ.card ∧ P.card = 3 ∧ Q.card = 3 ∧
          Disjoint A P ∧ Disjoint Aᶜ Q ∧
          (∀ x ∈ P, insert x A ∈ S ∨ (insert x A)ᶜ ∈ S) ∧
          (∀ y ∈ Q, insert y Aᶜ ∈ S ∨ (insert y Aᶜ)ᶜ ∈ S)
      · obtain ⟨A, P, Q, ha, hb, hP, hQ, hAP, hAQ, hf, hg⟩ := hpart
        have hUcard : (A ∪ P).card = A.card + 3 := by
          rw [Finset.card_union_of_disjoint hAP, hP]
        have hVcard : (Aᶜ ∪ Q).card = Aᶜ.card + 3 := by
          rw [Finset.card_union_of_disjoint hAQ, hQ]
        have hab : A.card + Aᶜ.card = m := by
          rw [Finset.card_add_card_compl]; simp
        have hU : (A ∪ P).card < m := by rw [hUcard]; omega
        have hV : (Aᶜ ∪ Q).card < m := by rw [hVcard]; omega
        have hlt1 : (A ∪ P).card + 1 < m := by rw [hUcard]; omega
        have hlt2 : (Aᶜ ∪ Q).card + 1 < m := by rw [hVcard]; omega
        obtain ⟨T1, hT1comp, hT1card⟩ :=
          two_weakly_compatible_split_projection_with_marker S hS (A ∪ P) hU
        obtain ⟨T2, hT2comp, hT2card⟩ :=
          two_weakly_compatible_split_projection_with_marker S hS (Aᶜ ∪ Q) hV
        have hT1bound : T1.card ≤ (K + 130) * ((A ∪ P).card + 1)^2 :=
          ih _ hlt1 (by omega) T1 hT1comp
        have hT2bound : T2.card ≤ (K + 130) * ((Aᶜ ∪ Q).card + 1)^2 :=
          ih _ hlt2 (by omega) T2 hT2comp
        have hS1 : (S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)).card ≤ (K + 130) * ((A ∪ P).card + 1)^2 :=
          le_trans hT1card hT1bound
        have hS2 : (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)).card ≤ (K + 130) * ((Aᶜ ∪ Q).card + 1)^2 :=
          le_trans hT2card hT2bound
        have hS3 : (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card ≤ 130 * A.card * Aᶜ.card :=
          two_weakly_compatible_split_crossing_bound S A P Q hS hP hQ hAP hAQ hf hg
        have hcard_le : S.card ≤ (S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)).card
              + (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)).card
              + (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card := by
          have hsub : S ⊆ (S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)) ∪
                     (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)) ∪
                     (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q) := by
            intro C hC
            simp only [Finset.mem_union, Finset.mem_filter]
            by_cases h1 : C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P
            · exact Or.inl (Or.inl ⟨hC, h1⟩)
            · by_cases h2 : C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q
              · exact Or.inl (Or.inr ⟨hC, h2⟩)
              · obtain ⟨h1a, h1b⟩ := not_or.mp h1
                obtain ⟨h2a, h2b⟩ := not_or.mp h2
                exact Or.inr ⟨hC, h1a, h1b, h2a, h2b⟩
          calc S.card ≤ ((S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)) ∪
                     (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)) ∪
                     (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q)).card := Finset.card_le_card hsub
            _ ≤ ((S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)) ∪
                     (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q))).card +
                (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card := Finset.card_union_le _ _
            _ ≤ ((S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)).card +
                (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)).card) +
                (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card := add_le_add (Finset.card_union_le _ _) (le_refl _)
        have hTot : S.card ≤ (K + 130) * ((A ∪ P).card + 1)^2
              + (K + 130) * ((Aᶜ ∪ Q).card + 1)^2 + 130 * A.card * Aᶜ.card := by
          calc S.card ≤ (S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)).card
                + (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)).card
                + (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card := hcard_le
            _ = ((S.filter (fun C => C ⊆ A ∪ P ∨ Cᶜ ⊆ A ∪ P)).card
                + (S.filter (fun C => C ⊆ Aᶜ ∪ Q ∨ Cᶜ ⊆ Aᶜ ∪ Q)).card)
                + (S.filter fun C => ¬ C ⊆ A ∪ P ∧ ¬ Cᶜ ⊆ A ∪ P ∧ ¬ C ⊆ Aᶜ ∪ Q ∧ ¬ Cᶜ ⊆ Aᶜ ∪ Q).card := rfl
            _ ≤ ((K + 130) * ((A ∪ P).card + 1)^2
                + (K + 130) * ((Aᶜ ∪ Q).card + 1)^2) + 130 * A.card * Aᶜ.card := add_le_add (add_le_add hS1 hS2) hS3
        have hfin : (K + 130) * ((A ∪ P).card + 1)^2
              + (K + 130) * ((Aᶜ ∪ Q).card + 1)^2 + 130 * A.card * Aᶜ.card ≤ (K + 130) * m^2 := by
          rw [hUcard, hVcard]
          have hcast : (((K+130)*(A.card+3+1)^2 + (K+130)*(Aᶜ.card+3+1)^2 + 130*A.card*Aᶜ.card : ℕ) : ℤ)
              ≤ (((K+130)*m^2 : ℕ) : ℤ) := by
            have ha' : (20:ℤ) ≤ (A.card:ℤ) := by exact_mod_cast ha
            have hb' : (20:ℤ) ≤ (Aᶜ.card:ℤ) := by exact_mod_cast hb
            have hm' : (m:ℤ) = (A.card:ℤ) + (Aᶜ.card:ℤ) := by exact_mod_cast hab.symm
            push_cast
            rw [hm']
            have h1 : 8*(A.card:ℤ)+8*(Aᶜ.card:ℤ)+32 ≤ (A.card:ℤ)*(Aᶜ.card:ℤ) := by nlinarith [ha', hb']
            have hK : (0:ℤ) ≤ (K:ℤ) := by positivity
            have habz : (0:ℤ) ≤ (A.card:ℤ)*(Aᶜ.card:ℤ) := by nlinarith
            have hKm : (0:ℤ) ≤ (K:ℤ)+130 := by linarith
            have h2 : ((K:ℤ)+130)*(8*(A.card:ℤ)+8*(Aᶜ.card:ℤ)+32) ≤ (2*(K:ℤ)+130)*((A.card:ℤ)*(Aᶜ.card:ℤ)) := by nlinarith [h1, hKm, habz, hK]
            nlinarith [h2, hK, ha', hb']
          exact_mod_cast hcast
        exact le_trans hTot hfin
      · have hnp : ∀ A P Q : Finset (Fin m), 20 ≤ A.card → 20 ≤ Aᶜ.card →
             P.card = 3 → Q.card = 3 → Disjoint A P → Disjoint Aᶜ Q →
             (∀ x ∈ P, insert x A ∈ S ∨ (insert x A)ᶜ ∈ S) →
             (∀ y ∈ Q, insert y Aᶜ ∈ S ∨ (insert y Aᶜ)ᶜ ∈ S) → False := by
          intro A P Q ha hb hP hQ hAP hAQ hf hg
          exact hpart ⟨A, P, Q, ha, hb, hP, hQ, hAP, hAQ, hf, hg⟩
        exact le_trans (hbase m S hm hS hnp) (Nat.mul_le_mul_right (m^2) (Nat.le_add_right K 130))
  intro n S _ hS
  exact key (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) S hS
