import AFTD.Prelude
import AFTD.Kb.Tcs.HammingGenericFullCoefficientThreshold

/-!
# hamming_generic_injection_fraction_field_threshold

Topic: combinatorics   Node: 2a759173cc14

Provenance: helper lemma. https://arxiv.org/html/2607.17261v1, Section 3, binary generic nonvanishing step

The generic injection sum over a finite coordinate set vanishes in the characteristic-two rational function field exactly when the set has fewer coordinates than generators.
-/

theorem hamming_generic_injection_fraction_field_threshold
    (n d : ℕ) (W : Finset (Fin n)) :
    (∑ f : (Fin d ↪ W), ∏ j : Fin d,
      algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2))
        (FractionRing (MvPolynomial (Fin n × Fin d) (ZMod 2)))
        (MvPolynomial.X ((f j).val, j))) = 0 ↔ W.card < d := by
  classical
  let K := FractionRing (MvPolynomial (Fin n × Fin d) (ZMod 2))
  let S : K := ∑ f : (Fin d ↪ W), ∏ j : Fin d,
    algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2)) K
      (MvPolynomial.X ((f j).val, j))
  have hne (hW : d ≤ W.card) : S ≠ 0 := by
    let q : MvPolynomial (W × Fin d) (ZMod 2) :=
      ∑ f : (Fin d ↪ W), ∏ j : Fin d, MvPolynomial.X (f j, j)
    have hq : q ≠ 0 := by
      intro hz
      have hc := (hamming_generic_full_coefficient_threshold W d).mp hz
      simp only [Fintype.card_coe] at hc
      omega
    let vmap : W × Fin d → Fin n × Fin d := fun p => (p.1.val, p.2)
    have hvmap : Function.Injective vmap := by
      rintro ⟨a, b⟩ ⟨c, e⟩ h
      simp only [vmap, Prod.mk.injEq] at h
      cases h with
      | intro h₁ h₂ =>
        have ha : a = c := Subtype.ext h₁
        cases ha
        cases h₂
        rfl
    let mapped : MvPolynomial (Fin n × Fin d) (ZMod 2) := MvPolynomial.rename vmap q
    have hmapped : mapped ≠ 0 := by
      intro hz
      apply hq
      apply MvPolynomial.rename_injective vmap hvmap
      simpa [mapped] using hz
    have hinj := IsFractionRing.injective
      (MvPolynomial (Fin n × Fin d) (ZMod 2)) (K)
    have hfield : algebraMap (MvPolynomial (Fin n × Fin d) (ZMod 2))
        (K) mapped ≠ 0 := by
      intro hz
      apply hmapped
      apply hinj
      simpa using hz
    simpa [S, mapped, q, vmap, map_sum, map_prod,
      MvPolynomial.rename_X] using hfield
  change S = 0 ↔ W.card < d
  constructor
  · intro hz
    by_contra h
    exact hne (Nat.le_of_not_gt h) hz
  · intro h
    dsimp [S]
    apply Finset.sum_eq_zero
    intro f hf
    have hle := Fintype.card_le_of_embedding f
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
