import AFTD.Prelude
import AFTD.Kb.Physics.CradleRepairedWaveFit

/-!
# cradle_backward_window_sum

Topic: classical_mechanics   Node: a745a0580077

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Sum w(k) times the energy on T∩[k,k+L) over k<N and interchange sums. Each j in T is covered by all L starts j+1−L through j. Their weights are at least w(j).

Let u,w be nonnegative real sequences with w nonincreasing. Suppose every length L≥1 window starting before N that meets T⊆[L,N) has sum of u at most dL, with d≥0. Then the sum of wu over T is at most d times the sum of w up to N−1.
-/

theorem cradle_backward_window_sum {L N : ℕ} (pL : 1 ≤ L) (u w : ℕ → ℝ)
    (pu : ∀ j, 0 ≤ u j) (pw : ∀ k, 0 ≤ w k) (hw : Antitone w)
    (T : Finset ℕ) (st : ∀ j ∈ T, L ≤ j ∧ j < N)
    {d : ℝ} (pd : 0 ≤ d)
    (test : ∀ k < N, (∃ j ∈ T, k ≤ j ∧ j < k+L) →
      (∑ j ∈ Finset.Ico k (k+L), u j) ≤ d*L) :
    (∑ j ∈ T, w j*u j) ≤ d*∑ k ∈ Finset.range N, w k := by
  have hLpos : (0:ℝ) < (L:ℝ) := by exact_mod_cast pL
  have hdL : 0 ≤ d * (L:ℝ) := mul_nonneg pd (le_of_lt hLpos)
  let g : ℕ → ℝ := fun k => ∑ j ∈ T.filter (fun j => k ≤ j ∧ j < k+L), u j
  have hg_bound : ∀ k < N, g k ≤ d * (L:ℝ) := by
    intro k hk
    by_cases hmeet : ∃ j ∈ T, k ≤ j ∧ j < k+L
    · have hsub : T.filter (fun j => k ≤ j ∧ j < k+L) ⊆ Finset.Ico k (k+L) := by
        intro j hj
        simp only [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨hj.2.1, hj.2.2⟩
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intro x hx hxnot; exact pu x)
      exact hsum.trans (test k hk hmeet)
    · have hempty : T.filter (fun j => k ≤ j ∧ j < k+L) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hcond
        exact hmeet ⟨j, hj, hcond⟩
      simp [g, hempty, hdL]
  have hAupper0 : (∑ k ∈ Finset.range N, w k * g k) ≤
      ∑ k ∈ Finset.range N, w k * (d * (L:ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hg_bound k (Finset.mem_range.mp hk)) (pw k)
  have hAupper : (∑ k ∈ Finset.range N, w k * g k) ≤
      d * (L:ℝ) * ∑ k ∈ Finset.range N, w k := by
    calc
      (∑ k ∈ Finset.range N, w k * g k)
          ≤ ∑ k ∈ Finset.range N, w k * (d * (L:ℝ)) := hAupper0
      _ = (∑ k ∈ Finset.range N, w k) * (d * (L:ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = d * (L:ℝ) * ∑ k ∈ Finset.range N, w k := by ring
  have hAeq : (∑ k ∈ Finset.range N, w k * g k) =
      ∑ j ∈ T, ∑ k ∈ Finset.range N,
        if k ≤ j ∧ j < k + L then w k * u j else 0 := by
    calc
      (∑ k ∈ Finset.range N, w k * g k)
          = ∑ k ∈ Finset.range N,
              w k * ∑ j ∈ T.filter (fun j => k ≤ j ∧ j < k+L), u j := rfl
      _ = ∑ k ∈ Finset.range N, ∑ j ∈ T.filter (fun j => k ≤ j ∧ j < k+L), w k * u j := by
          simp_rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range N, ∑ j ∈ T,
            if k ≤ j ∧ j < k+L then w k * u j else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_filter]
      _ = ∑ j ∈ T, ∑ k ∈ Finset.range N,
            if k ≤ j ∧ j < k + L then w k * u j else 0 := Finset.sum_comm
  have hinner : ∀ j ∈ T, (L:ℝ) * (w j * u j) ≤
      ∑ k ∈ Finset.range N,
        if k ≤ j ∧ j < k + L then w k * u j else 0 := by
    intro j hjT
    obtain ⟨hjL, hjN⟩ := st j hjT
    let I := Finset.Ico (j + 1 - L) (j + 1)
    have hI_sub : I ⊆ Finset.range N := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    have hcondI : ∀ k ∈ I, k ≤ j ∧ j < k + L := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      constructor
      · omega
      · have hbase : j + 1 - L + L = j + 1 := Nat.sub_add_cancel (by omega)
        have hkL : (j + 1 - L) + L ≤ k + L := Nat.add_le_add_right hk.1 L
        omega
    have hcard : I.card = L := by
      rw [Nat.card_Ico]
      omega
    have hI_ge : (L:ℝ) * (w j * u j) ≤ ∑ k ∈ I, w k * u j := by
      have hterm : ∀ k ∈ I, w j * u j ≤ w k * u j := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkj : k ≤ j := by omega
        exact mul_le_mul_of_nonneg_right (hw hkj) (pu j)
      have hsumge : ∑ k ∈ I, w j * u j ≤ ∑ k ∈ I, w k * u j :=
        Finset.sum_le_sum hterm
      have hconst : ∑ k ∈ I, w j * u j = (L:ℝ) * (w j * u j) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      rw [← hconst]
      exact hsumge
    have hIfilter : ∑ k ∈ I,
        (if k ≤ j ∧ j < k + L then w k * u j else 0) = ∑ k ∈ I, w k * u j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos (hcondI k hk)]
    have hI_subsum : ∑ k ∈ I,
        (if k ≤ j ∧ j < k + L then w k * u j else 0) ≤
        ∑ k ∈ Finset.range N,
        (if k ≤ j ∧ j < k + L then w k * u j else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hI_sub
      intro k hkrange hknotI
      split_ifs
      · exact mul_nonneg (pw k) (pu j)
      · exact le_rfl
    calc
      (L:ℝ) * (w j * u j) ≤ ∑ k ∈ I, w k * u j := hI_ge
      _ = ∑ k ∈ I, (if k ≤ j ∧ j < k + L then w k * u j else 0) := hIfilter.symm
      _ ≤ ∑ k ∈ Finset.range N,
            (if k ≤ j ∧ j < k + L then w k * u j else 0) := hI_subsum
  have hAlower : (L:ℝ) * ∑ j ∈ T, w j * u j ≤
      ∑ k ∈ Finset.range N, w k * g k := by
    rw [Finset.mul_sum, hAeq]
    apply Finset.sum_le_sum
    intro j hjT
    exact hinner j hjT
  have hcomb : (L:ℝ) * (∑ j ∈ T, w j * u j) ≤
      (L:ℝ) * (d * ∑ k ∈ Finset.range N, w k) := by
    calc
      (L:ℝ) * (∑ j ∈ T, w j * u j)
          ≤ ∑ k ∈ Finset.range N, w k * g k := hAlower
      _ ≤ d * (L:ℝ) * ∑ k ∈ Finset.range N, w k := hAupper
      _ = (L:ℝ) * (d * ∑ k ∈ Finset.range N, w k) := by ring
  exact le_of_mul_le_mul_left hcomb hLpos
