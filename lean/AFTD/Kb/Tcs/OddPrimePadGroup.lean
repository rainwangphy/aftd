import AFTD.Prelude

/-!
# odd_prime_pad_group

Topic: graphs   Node: de3cec9b62cf

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For naturals p and b and a finite set A of at most b natural numbers each at least p, there is a length b list R of natural numbers whose positive entries lie in A without repetition. All ratios p/Rᵢ lie in [0,1], treating division by zero as zero, and their sum is the sum of p/r over A.
-/

theorem odd_prime_pad_group {b p : ℕ} (A : Finset ℕ) (hb : A.card ≤ b)
    (hle : ∀ r ∈ A, p ≤ r) :
    ∃ R : Fin b → ℕ, (∀ i, 0 < R i → R i ∈ A) ∧
      (∀ i j, 0 < R i → R i = R j → i = j) ∧
      (∀ i, (p:ℝ)/R i ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ r ∈ A, (p:ℝ)/r = ∑ i, (p:ℝ)/R i := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin b) by simpa using hb)
  let R := Function.extend f (fun r : A => r.val) (fun _ => 0)
  have re (r : A) : R (f r) = r.val := f.injective.extend_apply _ _ _
  have rz (i : Fin b) (hi : i ∉ Set.range f) : R i = 0 :=
    Function.extend_apply' _ _ _ hi
  have mem (i : Fin b) (hi : 0 < R i) : i ∈ Set.range f :=
    Classical.byContradiction fun h => hi.ne' (rz i h)
  refine ⟨R,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨r,rfl⟩ := mem _ hi
    rw [re]
    exact r.property
  · intro i j hi he
    have hj := hi.trans_eq he
    obtain ⟨r,rfl⟩ := mem _ hi
    obtain ⟨s,rfl⟩ := mem _ hj
    rw [re,re] at he
    exact congrArg f (Subtype.ext he)
  · intro i
    refine ⟨by positivity,?_⟩
    by_cases h : i ∈ Set.range f
    · obtain ⟨r,rfl⟩ := h
      rw [re]
      exact div_le_one_of_le₀ (by exact_mod_cast hle _ r.property) (by positivity)
    simp [rz _ h]
  rw [← Finset.sum_coe_sort]
  apply Fintype.sum_of_injective f f.injective
  · intro i hi
    simp [rz _ hi]
  · intro r
    simp only [re]
