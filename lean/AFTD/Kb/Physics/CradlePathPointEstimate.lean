import AFTD.Prelude

/-!
# cradle_path_point_estimate

Topic: classical_mechanics   Node: c994cc5ba675

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For any real path vector v on n+1 sites, the fourth power at a site is at most four times its squared norm times the sum of the initial square and all squared sums of neighbors.
-/

private theorem cradle_path_point_estimate_sum_sq_diff_le (w : ℕ → ℝ) (m : ℕ) :
    (w 0)^2 + (∑ k ∈ Finset.range m, (w (k+1) - w k)^2) ≤
      4 * ∑ k ∈ Finset.range (m+1), (w k)^2 := by
  have hstep : ∀ k ∈ Finset.range m, (w (k+1) - w k)^2 ≤ 2 * ((w (k+1))^2 + (w k)^2) := by
    intro k hk
    nlinarith [sq_nonneg (w (k+1) + w k)]
  have hsum : (∑ k ∈ Finset.range m, (w (k+1) - w k)^2) ≤
      ∑ k ∈ Finset.range m, 2 * ((w (k+1))^2 + (w k)^2) :=
    Finset.sum_le_sum hstep
  have hS1 : ∑ k ∈ Finset.range (m+1), (w k)^2 =
      ∑ k ∈ Finset.range m, (w (k+1))^2 + (w 0)^2 :=
    Finset.sum_range_succ' (fun k => (w k)^2) m
  have hS2 : ∑ k ∈ Finset.range (m+1), (w k)^2 =
      ∑ k ∈ Finset.range m, (w k)^2 + (w m)^2 :=
    Finset.sum_range_succ (fun k => (w k)^2) m
  have hrhs : ∑ k ∈ Finset.range m, 2 * ((w (k+1))^2 + (w k)^2) =
      2 * ((∑ k ∈ Finset.range m, (w (k+1))^2) + ∑ k ∈ Finset.range m, (w k)^2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hrhs] at hsum
  nlinarith [sq_nonneg (w 0), sq_nonneg (w m), hsum, hS1, hS2]

theorem cradle_path_point_estimate {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    (v i)^4 ≤ 4 * (∑ j, (v j)^2) *
      ((v 0)^2 + ∑ j : Fin n, (v j.castSucc + v j.succ)^2) := by
  classical
  let w : ℕ → ℝ := fun k => if h : k < n + 1 then v ⟨k, h⟩ else 0
  have hw : ∀ (k : ℕ) (hk : k < n + 1), w k = v ⟨k, hk⟩ := by
    intro k hk
    dsimp [w]
    rw [dif_pos hk]
  have hval : ∀ j : Fin (n+1), v j = w j.val := by
    intro j
    rw [← hw j.val j.isLt]
  have hw0 : w 0 = v 0 := by
    calc w 0 = v ⟨0, Nat.succ_pos n⟩ := hw 0 (Nat.succ_pos n)
      _ = v 0 := by rfl
  let T : ℝ := ∑ j : Fin (n+1), (v j)^2
  let A : ℝ := (v 0)^2 + ∑ j : Fin n, (v j.castSucc + v j.succ)^2
  let Tw : ℝ := ∑ k ∈ Finset.range (n+1), (w k)^2
  let Aw : ℝ := (w 0)^2 + ∑ k ∈ Finset.range n, (w (k+1) + w k)^2
  have hT : T = Tw := by
    calc T = ∑ j : Fin (n+1), (w j.val)^2 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hval j]
      _ = Tw := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (w k)^2) (n+1)]
  have hA : A = Aw := by
    have hsumA : (∑ j : Fin n, (v j.castSucc + v j.succ)^2) =
        ∑ k ∈ Finset.range n, (w (k+1) + w k)^2 := by
      calc (∑ j : Fin n, (v j.castSucc + v j.succ)^2)
          = ∑ j : Fin n, (w (j.val + 1) + w j.val)^2 := by
              apply Finset.sum_congr rfl
              intro j hj
              rw [hval j.castSucc, hval j.succ]
              simp
              ring
          _ = ∑ k ∈ Finset.range n, (w (k+1) + w k)^2 := by
              rw [Fin.sum_univ_eq_sum_range (fun k => (w (k+1) + w k)^2) n]
    simp only [A, Aw]
    rw [hw0, hsumA]
  let m : ℕ := i.val
  have hm : m < n + 1 := i.isLt
  have hmn : m ≤ n := by omega
  have hwm : w m = v i := by
    change w i.val = v i
    rw [hw i.val i.isLt]
  let d : ℕ → ℝ := fun k => if k = 0 then w 0 else w k - w (k - 1)
  let g : ℕ → ℝ := fun k => if k = 0 then w 0 else w k + w (k - 1)
  have hdg : (∑ k ∈ Finset.range (m+1), d k * g k) = (w m)^2 := by
    rw [Finset.sum_range_succ' (fun k => d k * g k) m]
    have hterm : ∀ k ∈ Finset.range m, d (k+1) * g (k+1) = (w (k+1))^2 - (w k)^2 := by
      intro k hk
      simp [d, g]
      ring
    have hsumterm : (∑ k ∈ Finset.range m, d (k+1) * g (k+1)) =
        ∑ k ∈ Finset.range m, ((w (k+1))^2 - (w k)^2) :=
      Finset.sum_congr rfl hterm
    have hd0 : d 0 * g 0 = (w 0)^2 := by simp [d, g]; ring
    rw [hsumterm, hd0, Finset.sum_range_sub (fun k => (w k)^2) m]
    ring
  have hD_eq : (∑ k ∈ Finset.range (m+1), (d k)^2) =
      (w 0)^2 + ∑ k ∈ Finset.range m, (w (k+1) - w k)^2 := by
    rw [Finset.sum_range_succ' (fun k => (d k)^2) m]
    have hterm : ∀ k ∈ Finset.range m, (d (k+1))^2 = (w (k+1) - w k)^2 := by
      intro k hk
      simp [d]
    have hsumterm : (∑ k ∈ Finset.range m, (d (k+1))^2) =
        ∑ k ∈ Finset.range m, (w (k+1) - w k)^2 :=
      Finset.sum_congr rfl hterm
    have hd0 : (d 0)^2 = (w 0)^2 := by simp [d]
    rw [hsumterm, hd0, add_comm]
  have hG_eq : (∑ k ∈ Finset.range (m+1), (g k)^2) =
      (w 0)^2 + ∑ k ∈ Finset.range m, (w (k+1) + w k)^2 := by
    rw [Finset.sum_range_succ' (fun k => (g k)^2) m]
    have hterm : ∀ k ∈ Finset.range m, (g (k+1))^2 = (w (k+1) + w k)^2 := by
      intro k hk
      simp [g]
    have hsumterm : (∑ k ∈ Finset.range m, (g (k+1))^2) =
        ∑ k ∈ Finset.range m, (w (k+1) + w k)^2 :=
      Finset.sum_congr rfl hterm
    have hg0 : (g 0)^2 = (w 0)^2 := by simp [g]
    rw [hsumterm, hg0, add_comm]
  have hD_small : (∑ k ∈ Finset.range (m+1), (d k)^2) ≤
      4 * ∑ k ∈ Finset.range (m+1), (w k)^2 := by
    rw [hD_eq]
    exact cradle_path_point_estimate_sum_sq_diff_le w m
  have hsum_m_le : (∑ k ∈ Finset.range (m+1), (w k)^2) ≤ Tw := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k hk hkn
      exact sq_nonneg (w k)
  have hD_le : (∑ k ∈ Finset.range (m+1), (d k)^2) ≤ 4 * Tw := by
    linarith
  have hG_le : (∑ k ∈ Finset.range (m+1), (g k)^2) ≤ Aw := by
    rw [hG_eq]
    have hs : (∑ k ∈ Finset.range m, (w (k+1) + w k)^2) ≤
        ∑ k ∈ Finset.range n, (w (k+1) + w k)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro k hk hkn
        exact sq_nonneg (w (k+1) + w k)
    linarith
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m+1)) d g
  rw [hdg] at hcauchy
  have hG_nonneg : 0 ≤ ∑ k ∈ Finset.range (m+1), (g k)^2 :=
    Finset.sum_nonneg (fun k hk => sq_nonneg (g k))
  have hTw_nonneg : 0 ≤ Tw := by
    apply Finset.sum_nonneg
    intro k hk
    exact sq_nonneg (w k)
  have hprod : (∑ k ∈ Finset.range (m+1), (d k)^2) *
      (∑ k ∈ Finset.range (m+1), (g k)^2) ≤ (4 * Tw) * Aw := by
    exact mul_le_mul hD_le hG_le hG_nonneg (by linarith)
  have hwm4 : ((w m)^2)^2 ≤ (4 * Tw) * Aw := le_trans hcauchy hprod
  have hwm4' : (w m)^4 ≤ (4 * Tw) * Aw := by
    have heq : (w m)^4 = ((w m)^2)^2 := by ring
    rw [heq]
    exact hwm4
  rw [← hwm]
  change (w m)^4 ≤ 4 * T * A
  rw [hT, hA]
  exact hwm4'
