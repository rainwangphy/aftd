import AFTD.Prelude

/-!
# wsept_rounding_variance

Topic: approximation   Node: bb95b63c26f8

Provenance: helper lemma. OP-3624, integral WSEPT comparison and sharp independent three-wave lists. Related to arXiv:2611.30731, Theorem 3 and Lemma 4.

The sum of y(1−y) for finitely many numbers in the unit interval dominates z(1−z) when z is any integer minus the sum of those numbers.
-/

theorem wsept_rounding_variance {ι : Type} (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1) (v : ℤ) :
    ((v : ℝ) - ∑ i ∈ s, y i) * (1 - ((v : ℝ) - ∑ i ∈ s, y i)) ≤
      ∑ i ∈ s, y i * (1 - y i) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    rcases (show v ≤ 0 ∨ 1 ≤ v by omega) with h|h
    · have h' : (v : ℝ) ≤ 0 := by exact_mod_cast h
      exact mul_nonpos_of_nonpos_of_nonneg h' (by linarith)
    · have h' : (1:ℝ) ≤ v := by exact_mod_cast h
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hh := fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have he := hy i (Finset.mem_insert_self i s)
    have h0 := ih hh v
    have h1 := ih hh (v-1)
    push_cast at h1
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr he.2),
      mul_le_mul_of_nonneg_left h1 he.1]
