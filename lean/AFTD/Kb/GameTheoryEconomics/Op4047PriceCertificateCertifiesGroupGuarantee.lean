import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsBivaluedPriceCertificate
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# op_4047_price_certificate_certifies_group_guarantee

Topic: fair_division   Node: d9529b752cb1

Provenance: formalization of a published result. Source: arXiv:2612.28336

If p is a price certificate for owned bundle X and complement partition C at factor c, then for any subset J of complement parts and any partition P of X ∪ ⋃_{j∈J} C_j into 1 + |J| parts, there exists a part P_k with c * v(P_k) ≤ v(X).
-/

/-- A price certificate guarantees that in every partition of X ∪ ⋃_{j∈J} C_j into 1 + |J| parts, some part has value at most 1/c times the owned bundle value. -/
theorem op_4047_price_certificate_certifies_group_guarantee
    {m n : ℕ} (u : Fin m → ℝ) (X : Finset (Fin m)) (c : ℝ)
    (C : Fin (n - 1) → Finset (Fin m)) (p : Fin m → ℝ)
    (hcert : is_bivalued_price_certificate u X c C p)
    (J : Finset (Fin (n - 1)))
    (P : Fin (1 + J.card) → Finset (Fin m))
    (hP_disj : ∀ k₁ k₂ : Fin (1 + J.card), k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hP_cover : Finset.univ.biUnion P = X ∪ J.biUnion C) :
    ∃ k : Fin (1 + J.card), c * additive_valuation u (P k) ≤ additive_valuation u X := by
  by_contra h
  push Not at h
  have hnonneg : ∀ g, 0 ≤ p g := hcert.1
  have hpX : additive_valuation p X < 1 := hcert.2.2.1
  have hpC : ∀ j, additive_valuation p (C j) ≤ 1 := hcert.2.2.2.1
  have hprice : ∀ Y, additive_valuation u X < c * additive_valuation u Y → 1 ≤ additive_valuation p Y := hcert.2.2.2.2
  have hEach : ∀ k : Fin (1 + J.card), 1 ≤ additive_valuation p (P k) := by
    intro k
    exact hprice (P k) (h k)
  have hsumP_ge : (1 + J.card : ℝ) ≤ ∑ k : Fin (1 + J.card), additive_valuation p (P k) := by
    calc
      (1 + J.card : ℝ) = ∑ _k : Fin (1 + J.card), (1 : ℝ) := by simp
      _ ≤ ∑ k : Fin (1 + J.card), additive_valuation p (P k) := by
        exact Finset.sum_le_sum (fun k _ => hEach k)
  have hsumP_eq : ∑ k : Fin (1 + J.card), additive_valuation p (P k)
      = additive_valuation p (X ∪ J.biUnion C) := by
    have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (1 + J.card)))) P := by
      intro a _ b _ hab
      exact hP_disj a b hab
    have hb := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin (1 + J.card)))) (t := P) (f := p) hpair
    rw [hP_cover] at hb
    simpa [additive_valuation] using hb.symm
  have h_union_le : ∀ S T : Finset (Fin m),
      ∑ x ∈ S ∪ T, p x ≤ ∑ x ∈ S, p x + ∑ x ∈ T, p x := by
    intro S T
    have h_inter_nonneg : 0 ≤ ∑ x ∈ S ∩ T, p x :=
      Finset.sum_nonneg (fun x _ => hnonneg x)
    have hUI := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := p)
    linarith
  have hbiUnion_le : ∀ K : Finset (Fin (n - 1)),
      ∑ x ∈ K.biUnion C, p x ≤ ∑ j ∈ K, ∑ x ∈ C j, p x := by
    intro K
    induction K using Finset.induction_on with
    | empty => simp
    | insert a K ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc
          ∑ x ∈ C a ∪ K.biUnion C, p x
              ≤ ∑ x ∈ C a, p x + ∑ x ∈ K.biUnion C, p x :=
                h_union_le (C a) (K.biUnion C)
          _ ≤ ∑ x ∈ C a, p x + ∑ j ∈ K, ∑ x ∈ C j, p x := by
                linarith
  have hsumC_le : ∑ j ∈ J, additive_valuation p (C j) ≤ (J.card : ℝ) := by
    calc
      ∑ j ∈ J, additive_valuation p (C j) ≤ ∑ _j ∈ J, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun j _ => hpC j)
      _ = (J.card : ℝ) := by simp
  have hupper : additive_valuation p (X ∪ J.biUnion C) < (1 + J.card : ℝ) := by
    calc
      additive_valuation p (X ∪ J.biUnion C)
          = ∑ x ∈ X ∪ J.biUnion C, p x := rfl
      _ ≤ ∑ x ∈ X, p x + ∑ x ∈ J.biUnion C, p x := h_union_le X (J.biUnion C)
      _ ≤ additive_valuation p X + ∑ j ∈ J, additive_valuation p (C j) := by
          have hb := hbiUnion_le J
          dsimp [additive_valuation] at hb ⊢
          linarith
      _ ≤ additive_valuation p X + (J.card : ℝ) := by linarith
      _ < (1 : ℝ) + (J.card : ℝ) := by linarith
      _ = (1 + J.card : ℝ) := by norm_num
  linarith
