import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bounded_oscillation_integer_layer_selection

Topic: elementary_number_theory   Node: aea9c6634c40

Provenance: helper lemma. AFTD, OP-197 campaign, supporting arXiv:2610.16562, Conjecture 1

Let n≥2 integer copies of a positive capacity vector C be filled exactly by integer reserves X and nonnegative integer block columns U with positive multiplicities E. Write b(j,i)=U(j,i)/C(i). Suppose X(i)≥d C(i) for a nonnegative rational d, the variation of each b(j,·) is at most osc(j), and every b(j,i)+sum osc≤d. Then one capacity vector is filled by submultiplicities of E and subcounts of X.
-/

private theorem crossing_common_interval
    {J I : Type*} [Fintype J] [DecidableEq J] (f : Finset J → I → ℚ)
    (lo hi : ℚ) (atStart : ∀ i, f ∅ i ≤ hi) (atEnd : ∀ i, lo ≤ f Finset.univ i)
    (oneStep : ∀ S j, j ∉ S → ∀ i k, f (insert j S) i - f S k ≤ hi - lo) :
    ∃ S, ∀ i, lo ≤ f S i ∧ f S i ≤ hi := by
  classical
  have go (T : Finset J) (hT : ∀ i, lo ≤ f T i) :
      ∃ S, ∀ i, lo ≤ f S i ∧ f S i ≤ hi := by
    induction T using Finset.induction_on with
    | empty => exact ⟨∅, fun i => ⟨hT i, atStart i⟩⟩
    | @insert j S hj ih =>
      by_cases prev : ∀ i, lo ≤ f S i
      · exact ih prev
      · push Not at prev
        obtain ⟨k, hk⟩ := prev
        exact ⟨insert j S, fun i => ⟨hT i, by linarith only [hk, oneStep S j hj i k]⟩⟩
  exact go Finset.univ atEnd

theorem bounded_oscillation_integer_layer_selection
    {J I : Type*} [Fintype J] (n : ℤ) (E : J → ℤ) (C X : I → ℤ) (U : J → I → ℤ)
    (d : ℚ) (osc : J → ℚ) (hn : 2 ≤ n) (hE : ∀ j, 0 < E j)
    (hC : ∀ i, 0 < C i) (hu : ∀ j i, 0 ≤ U j i) (hd : 0 ≤ d)
    (total : ∀ i, X i + ∑ j, E j * U j i = n * C i)
    (reserve : ∀ i, d * (C i : ℚ) ≤ X i)
    (variation : ∀ j i k, |(U j i : ℚ) / C i - (U j k : ℚ) / C k| ≤ osc j)
    (step : ∀ j i, (U j i : ℚ) / C i + ∑ k, osc k ≤ d) :
    ∃ (p : J → ℤ) (Y : I → ℤ), (∀ j, 0 ≤ p j ∧ p j ≤ E j) ∧
      (∀ i, 0 ≤ Y i ∧ Y i ≤ X i) ∧ ∀ i, Y i + ∑ j, p j * U j i = C i := by
  classical
  let b (j : J) (i : I) : ℚ := (U j i : ℚ) / C i
  let coeff (S : Finset J) (j : J) : ℚ :=
    (if j ∈ S then (n : ℚ) else 0) - (E j % n : ℤ)
  let F (S : Finset J) (i : I) : ℚ := ∑ j, coeff S j * b j i
  have np : 0 < n := by omega
  have npq : (0 : ℚ) < n := by exact_mod_cast np
  have nz (j) : 0 ≤ E j % n := Int.emod_nonneg _ np.ne'
  have nl (j) : E j % n < n := Int.emod_lt_of_pos _ np
  have w (S : Finset J) (j : J) : |coeff S j| ≤ (n : ℚ) := by
    have z : (0 : ℚ) ≤ (E j % n : ℤ) := by exact_mod_cast nz j
    have l : ((E j % n : ℤ) : ℚ) < n := by exact_mod_cast nl j
    unfold coeff
    split <;> rw [abs_le] <;> constructor <;> linarith
  have drift (S : Finset J) (i k : I) : F S i - F S k ≤ (n : ℚ) * ∑ j, osc j := by
    simp only [F, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub]
    apply Finset.sum_le_sum
    intro j _
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (w S j) (variation j i k) (abs_nonneg _) npq.le)
  have jump (S : Finset J) (j : J) (hj : j ∉ S) (i : I) :
      F (insert j S) i = F S i + (n : ℚ) * b j i := by
    have split (k : J) : coeff (insert j S) k * b k i =
        coeff S k * b k i + (if k = j then (n : ℚ) * b j i else 0) := by
      by_cases h : k = j
      · subst k
        simp [coeff, hj, sub_mul] <;> ring
      · simp [coeff, h]
    simp [F, split, Finset.sum_add_distrib]
  let lo : ℚ := -((n : ℚ) - 1) * d
  have lo0 : lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by exact_mod_cast (show (0:ℤ) ≤ n-1 by omega))) hd
  have start (i : I) : F ∅ i ≤ d := by
    apply le_trans _ hd
    apply Finset.sum_nonpos
    intro j _
    have z : (0 : ℚ) ≤ (E j % n : ℤ) := by exact_mod_cast nz j
    exact mul_nonpos_of_nonpos_of_nonneg (by simpa [coeff] using neg_nonpos.mpr z)
      (div_nonneg (by exact_mod_cast hu j i) (by exact_mod_cast (hC i).le))
  have finish (i : I) : lo ≤ F Finset.univ i := by
    apply lo0.trans
    apply Finset.sum_nonneg
    intro j _
    have l : ((E j % n : ℤ) : ℚ) ≤ n := by exact_mod_cast (nl j).le
    exact mul_nonneg (by simpa [coeff] using sub_nonneg.mpr l)
      (div_nonneg (by exact_mod_cast hu j i) (by exact_mod_cast (hC i).le))
  obtain ⟨S, good⟩ := crossing_common_interval F lo d start finish (by
    intro S j hj i k
    rw [jump S j hj i]
    have h := mul_le_mul_of_nonneg_left (step j i) npq.le
    change (n : ℚ) * (b j i + ∑ j, osc j) ≤ _ at h
    dsimp [lo]
    nlinarith only [drift S i k, h])
  let p (j : J) := E j / n + if j ∈ S then 1 else 0
  let Y (i : I) := C i - ∑ j, p j * U j i
  have hcoeff (j) : coeff S j = ((n * p j - E j : ℤ) : ℚ) := by
    have eq := Int.emod_add_mul_ediv (E j) n
    have cast : ((E j % n : ℤ) : ℚ) + (n : ℚ) * (E j / n : ℤ) = E j := by exact_mod_cast eq
    by_cases h : j ∈ S <;> simp [coeff, p, h, mul_add] <;> linarith only [cast]
  have scaled (i) : F S i * C i = ((X i - n * Y i : ℤ) : ℚ) := by
    have cp : (C i : ℚ) ≠ 0 := by exact_mod_cast (hC i).ne'
    have summand (j) : coeff S j * b j i * C i = (((n*p j-E j)*U j i : ℤ) : ℚ) := by
      rw [hcoeff]; dsimp [b]; push_cast; field_simp
    simp only [F, Finset.sum_mul, summand, ← Int.cast_sum]
    apply congrArg (fun z : ℤ => (z : ℚ))
    simp only [Y, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination -(total i)
  refine ⟨p, Y, ?_, ?_, fun i => sub_add_cancel _ _⟩
  · intro j
    have le : E j / n < E j := (Int.ediv_lt_iff_lt_mul np).mpr (by nlinarith only [mul_pos (hE j) (show 0 < n-1 by omega)])
    have z : 0 ≤ E j / n := Int.ediv_nonneg (hE j).le np.le
    dsimp [p]; split <;> omega
  · intro i
    have cp : (0 : ℚ) ≤ C i := by exact_mod_cast (hC i).le
    have bounds := good i
    have lower := mul_le_mul_of_nonneg_right bounds.1 cp
    have upper := mul_le_mul_of_nonneg_right bounds.2 cp
    rw [scaled] at lower upper
    dsimp [lo] at lower
    push_cast at lower upper
    have h := mul_le_mul_of_nonneg_left (reserve i) (show 0 ≤ (n:ℚ)-1 by exact_mod_cast (show (0:ℤ) ≤ n-1 by omega))
    constructor
    · have : (0:ℚ) ≤ Y i := (mul_nonneg_iff_of_pos_left npq).mp (by linarith only [upper,reserve i])
      exact_mod_cast this
    · have : (Y i : ℚ) ≤ X i := (mul_le_mul_iff_right₀ npq).mp (by nlinarith only [lower,h])
      exact_mod_cast this
