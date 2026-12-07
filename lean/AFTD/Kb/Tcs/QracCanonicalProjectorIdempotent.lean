import AFTD.Prelude
import AFTD.Kb.Tcs.QracCanonicalProjector
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCliffordGeneratorAnticommute
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# qrac_canonical_projector_idempotent

Topic: quantum   Node: acc13ae34d63

Provenance: helper lemma. Sanity lemma for qrac_canonical_projector; arXiv:2612.05055 Eq. (18).

For every n ≥ 1, qrac_canonical_projector n is idempotent: its square is itself.
-/

namespace QracCanon
open Finset

theorem gen_diag {n : ℕ} (i : Fin n) (x : Fin n → Bool) : qrac_clifford_generator n i x x = 0 := by
  rw [gen_apply, if_neg]
  intro h
  have := congrFun h i
  simp at this

theorem gen_symm {n : ℕ} (i : Fin n) (x y : Fin n → Bool) :
    qrac_clifford_generator n i x y = qrac_clifford_generator n i y x := by
  rw [gen_apply, gen_apply]
  by_cases h : y = Function.update x i (!(x i))
  · have h' : x = Function.update y i (!(y i)) := by subst h; simp
    rw [if_pos h', if_pos h]
    rw [h, sgn_flip_ge x i i le_rfl]
  · have h' : ¬ x = Function.update y i (!(y i)) := by
      intro hx; apply h; subst hx; simp
    rw [if_neg h', if_neg h]

theorem gen_star {n : ℕ} (i : Fin n) (x y : Fin n → Bool) :
    star (qrac_clifford_generator n i x y) = qrac_clifford_generator n i x y := by
  rw [gen_apply]; unfold sgn; split_ifs <;> simp

theorem proj_apply (n : ℕ) (y x : Fin n → Bool) :
    qrac_canonical_projector n y x = (1/2 : ℂ) * ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x +
      ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) * ∑ i : Fin n, qrac_clifford_generator n i y x) := by
  unfold qrac_canonical_projector
  simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply]

theorem proj_star_symm (n : ℕ) (z x : Fin n → Bool) :
    star (qrac_canonical_projector n z x) = qrac_canonical_projector n x z := by
  rw [proj_apply, proj_apply]
  have h1 : star ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x z := by
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : z = x
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp
  have h2 : star (∑ i : Fin n, qrac_clifford_generator n i z x) =
      ∑ i : Fin n, qrac_clifford_generator n i x z := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [gen_star, gen_symm]
  rw [star_mul', star_add, star_mul', h1, h2]
  simp

theorem sum_gen_sq (n : ℕ) :
    (∑ i : Fin n, qrac_clifford_generator n i) * (∑ i : Fin n, qrac_clifford_generator n i) =
      (n : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have h1 : (∑ i : Fin n, qrac_clifford_generator n i) * (∑ i : Fin n, qrac_clifford_generator n i) =
      ∑ i : Fin n, ∑ j : Fin n, qrac_clifford_generator n i * qrac_clifford_generator n j :=
    Finset.sum_mul_sum _ _ _ _
  have h2 : (∑ i : Fin n, qrac_clifford_generator n i) * (∑ i : Fin n, qrac_clifford_generator n i) =
      ∑ i : Fin n, ∑ j : Fin n, qrac_clifford_generator n j * qrac_clifford_generator n i := by
    rw [h1, Finset.sum_comm]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (qrac_clifford_generator n i * qrac_clifford_generator n j +
      qrac_clifford_generator n j * qrac_clifford_generator n i) =
      ((2 : ℂ) * n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    have : ∀ i : Fin n, ∑ j : Fin n, (qrac_clifford_generator n i * qrac_clifford_generator n j +
        qrac_clifford_generator n j * qrac_clifford_generator n i) =
        (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [qrac_clifford_generator_mul_self, two_smul]
      · intro j _ hji
        exact qrac_clifford_generator_anticommute n i j (Ne.symm hji)
      · intro h; exact absurd (mem_univ i) h
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; ring
  have h4 : (∑ i : Fin n, qrac_clifford_generator n i) * (∑ i : Fin n, qrac_clifford_generator n i) +
      (∑ i : Fin n, qrac_clifford_generator n i) * (∑ i : Fin n, qrac_clifford_generator n i) =
      ((2 : ℂ) * n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    exact h3
  have h5 : (2 : ℂ) • ((∑ i : Fin n, qrac_clifford_generator n i) * (∑ i : Fin n, qrac_clifford_generator n i)) =
      (2 : ℂ) • ((n : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
    rw [two_smul, h4, smul_smul]
  exact smul_right_injective _ (two_ne_zero) h5

end QracCanon

theorem qrac_canonical_projector_idempotent (n : ℕ) (hn : 1 ≤ n) :
    qrac_canonical_projector n * qrac_canonical_projector n = qrac_canonical_projector n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.mul_self_sqrt hn0.le
  have hr : (1 / Real.sqrt n) * (1 / Real.sqrt n) * (n:ℝ) = 1 := by
    rw [div_mul_div_comm, one_mul, hs, one_div, inv_mul_cancel₀ hn0.ne']
  have hc : ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) * (n:ℂ) = 1 := by
    exact_mod_cast hr
  have hJ : (((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) • ∑ i : Fin n, qrac_clifford_generator n i) *
      (((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) • ∑ i : Fin n, qrac_clifford_generator n i) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, QracCanon.sum_gen_sq, smul_smul, smul_smul, hc, one_smul]
  unfold qrac_canonical_projector
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hJ]
  module
