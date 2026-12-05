import AFTD.Prelude

/-!
# finite_falling_factorial_moment_separation

Topic: combinatorics   Node: 4a3117b6c3a5

Provenance: helper lemma. Triangular falling-factorial inversion for terminal-orbit observations related to arXiv:2612.02091v1, Conjecture 4.4.

A finitely supported rational weight on natural numbers is zero when all of its falling-factorial moments vanish.
-/

open Finset in
theorem finite_falling_factorial_moment_separation (S : Finset ℕ) (a : ℕ → ℚ)
    (h : ∀ k : ℕ, ∑ s ∈ S, a s * (s.descFactorial k : ℚ) = 0) :
    ∀ s ∈ S, a s = 0 := by
  classical
  revert h
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    by_cases hn : S.Nonempty
    · let m := S.max' hn
      have hm : m ∈ S := Finset.max'_mem S hn
      have hlt : ∀ s ∈ S.erase m, s < m := by
        intro s hs
        exact Finset.lt_max'_of_mem_erase_max' S hn hs
      have hother : ∑ s ∈ S.erase m, a s * (s.descFactorial m : ℚ) = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (hlt s hs)]
        simp
      have htop : a m * (m.factorial : ℚ) = 0 := by
        have hz := h m
        rw [← Finset.sum_erase_add _ _ hm] at hz
        rw [hother] at hz
        simpa [Nat.descFactorial_self] using hz
      have ham : a m = 0 := by
        rcases mul_eq_zero.mp htop with ha | hf
        · exact ha
        · have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
          exact False.elim (this hf)
      have hrest : ∀ k, ∑ s ∈ S.erase m, a s * (s.descFactorial k : ℚ) = 0 := by
        intro k
        have hz := h k
        rw [← Finset.sum_erase_add _ _ hm] at hz
        simpa [ham] using hz
      have hss : S.erase m ⊂ S := Finset.erase_ssubset hm
      have hrec := ih (S.erase m) hss hrest
      intro s hs
      by_cases he : s = m
      · simpa [he] using ham
      · exact hrec s (Finset.mem_erase.mpr ⟨he, hs⟩)
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [this]
