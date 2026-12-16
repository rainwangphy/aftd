import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainIntervalNormComparison
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# spring_chain_two_parity_interval_norm

Topic: classical_mechanics   Node: 26baacb62959

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the grid t equal to u on even indices and v on odd ones. It has spacing ≥G/2 since shifts are bounded by four. Use CradleLowPick.realize at t. Apply spring_chain_interval_norm_comparison twice at G and G/2. Multiply the scales, using 192+384+192·384/12800<600.

Given two spectral systems with increasing frequencies starting at zero, assume u has spacing G per index, the shifts to v are at most four and their sum on each parity within any interval of length L is bounded by C√L in absolute value. For C≥1, G≥12800C there is a positive rescaling of the second weights making every polynomial squared norm up to degree n/2 differ by at most 600C/G times the original squared norm.
-/

lemma spring_chain_two_parity_interval_norm_algebraic (a b_val c z1 z2 C G : ℝ)
    (hz1 : 0 < z1)
    (hpc : 1 ≤ C)
    (hpg : 12800 * C ≤ G)
    (h1 : |z1 * c - a| ≤ (192 * C / G) * a)
    (h2 : |z2 * b_val - c| ≤ (384 * C / G) * c) :
    |(z1 * z2) * b_val - a| ≤ (600 * C / G) * a := by
  have hC : 0 < C := by linarith
  have hG : 0 < G := by linarith
  have ha : 0 ≤ a := by
    have h_abs : 0 ≤ |z1 * c - a| := abs_nonneg _
    have h_pos : 0 < 192 * C / G := by positivity
    nlinarith
  have h_le1 : z1 * c ≤ (1 + 192 * C / G) * a := by
    have := (abs_le.mp h1).2
    linarith
  have h_tri : |(z1 * z2) * b_val - a| ≤ z1 * |z2 * b_val - c| + |z1 * c - a| := by
    calc
      |(z1 * z2) * b_val - a| = |z1 * (z2 * b_val - c) + (z1 * c - a)| := by
        congr 1; ring
      _ ≤ |z1 * (z2 * b_val - c)| + |z1 * c - a| := abs_add_le _ _
      _ = z1 * |z2 * b_val - c| + |z1 * c - a| := by
        rw [abs_mul, abs_of_pos hz1]
  have h_bound : |(z1 * z2) * b_val - a| ≤
      ((192 * C / G) + (384 * C / G) + (192 * C / G) * (384 * C / G)) * a := by
    have h_c_nonneg : 0 ≤ 384 * C / G := by positivity
    calc
      |(z1 * z2) * b_val - a| ≤ z1 * |z2 * b_val - c| + |z1 * c - a| := h_tri
      _ ≤ z1 * ((384 * C / G) * c) + (192 * C / G) * a := by
        have := mul_le_mul_of_nonneg_left h2 (le_of_lt hz1)
        linarith
      _ = (384 * C / G) * (z1 * c) + (192 * C / G) * a := by ring
      _ ≤ (384 * C / G) * ((1 + 192 * C / G) * a) + (192 * C / G) * a := by
        have := mul_le_mul_of_nonneg_left h_le1 h_c_nonneg
        linarith
      _ = ((192 * C / G) + (384 * C / G) + (192 * C / G) * (384 * C / G)) * a := by ring
  have h_coeff : (192 * C / G) + (384 * C / G) + (192 * C / G) * (384 * C / G) ≤ 600 * C / G := by
    have h1 : (192 * C / G) + (384 * C / G) + (192 * C / G) * (384 * C / G) =
        (C / G) * (576 + 73728 * (C / G)) := by ring
    have h2 : 600 * C / G = (C / G) * 600 := by ring
    rw [h1, h2]
    have h_CG : C / G ≤ 1 / 12800 := by
      rw [div_le_iff₀ hG]
      linarith
    have h_sum : 576 + 73728 * (C / G) ≤ 600 := by
      have : 73728 * (C / G) ≤ 73728 * (1 / 12800) := by
        exact mul_le_mul_of_nonneg_left h_CG (by norm_num)
      linarith
    have hCG_pos : 0 ≤ C / G := by positivity
    exact mul_le_mul_of_nonneg_left h_sum hCG_pos
  exact h_bound.trans (mul_le_mul_of_nonneg_right h_coeff ha)

theorem spring_chain_two_parity_interval_norm {n : ℕ} (pn : 1 ≤ n)
    {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {G C : ℝ}
    (V : CradleCuts.Spectral (fun i => u i^2) m k)
    (W : CradleCuts.Spectral (fun i => v i^2) M K)
    (u0 : u 0=0) (v0 : v 0=0) (mv : StrictMono v)
    (pc : 1 ≤ C) (pg : 12800*C ≤ G)
    (sep : ∀ i j : Fin (n+1), i ≤ j → G*((j.val:ℝ)-i.val) ≤ u j-u i)
    (short : ∀ j, |v j-u j| ≤ 4)
    (cost : ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) :
    ∃ z : ℝ, 0 < z ∧ ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      let a := ∑ j, V.p j*(p.eval (u j^2))^2
      let b := z*(∑ j, W.p j*(p.eval (v j^2))^2)
      |b-a| ≤ (600*C/G)*a := by
  classical
  let t : Fin (n+1) → ℝ := fun j => if (-1 : ℝ)^j.val = 1 then u j else v j
  have t0 : t 0 = 0 := by
    change (if (-1 : ℝ)^(0 : Fin (n+1)).val = 1 then u 0 else v 0) = 0
    have h0 : (-1 : ℝ)^(0 : Fin (n+1)).val = 1 := by
      change (-1 : ℝ)^0 = 1
      norm_num
    rw [if_pos h0, u0]
  have short_tu : ∀ j, |t j - u j| ≤ 4 := by
    intro j
    dsimp [t]
    rcases neg_one_pow_eq_or ℝ j.val with h1 | h2
    · rw [if_pos h1, sub_self, abs_zero]
      linarith
    · have : (-1 : ℝ)^j.val ≠ 1 := by rw [h2]; norm_num
      rw [if_neg this]
      exact short j
  have short_vt : ∀ j, |v j - t j| ≤ 4 := by
    intro j
    dsimp [t]
    rcases neg_one_pow_eq_or ℝ j.val with h1 | h2
    · rw [if_pos h1]
      exact short j
    · have : (-1 : ℝ)^j.val ≠ 1 := by rw [h2]; norm_num
      rw [if_neg this, sub_self, abs_zero]
      linarith
  have sep_t : ∀ i j : Fin (n+1), i ≤ j → (G / 2) * ((j.val:ℝ) - i.val) ≤ t j - t i := by
    intro i j hij
    have hG : 12800 ≤ G := by linarith [pc, pg]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hlt_val : i.val < j.val := hlt
      have hd : 1 ≤ (j.val:ℝ) - i.val := by
        have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt_val
        linarith
      have hu := sep i j hij
      have htj := abs_le.mp (short_tu j)
      have hti := abs_le.mp (short_tu i)
      have ht : u j - u i - 8 ≤ t j - t i := by linarith [htj.1, hti.2]
      have hG2 : 8 ≤ (G / 2) * ((j.val:ℝ) - i.val) := by
        have : 6400 ≤ G / 2 := by linarith
        nlinarith
      linarith
  have smt : StrictMono t := by
    intro i j hij
    have hG_pos : 0 < G / 2 := by linarith [pc, pg]
    have hle := sep_t i j (le_of_lt hij)
    have hd : 0 < (j.val:ℝ) - i.val := by
      have : (i.val : ℝ) < j.val := by exact_mod_cast hij
      linarith
    have hpos : 0 < (G / 2) * ((j.val:ℝ) - i.val) := mul_pos hG_pos hd
    linarith
  obtain ⟨m', k', ⟨T⟩, -⟩ := CradleLowPick.realize t0 smt
  have cost_tu : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (t l - u l)| ≤ C * Real.sqrt ((j.val:ℝ) + 1 - i.val) := by
    intro i j hij
    have h_sum : ∑ l ∈ Finset.Icc i j, (t l - u l) =
        ∑ l ∈ Finset.Icc i j, (if (-1 : ℝ)^l.val = -1 then v l - u l else 0) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      dsimp [t]
      rcases neg_one_pow_eq_or ℝ l.val with h1 | h2
      · rw [if_pos h1, sub_self]
        have : (-1 : ℝ)^l.val ≠ -1 := by rw [h1]; norm_num
        rw [if_neg this]
      · have : (-1 : ℝ)^l.val ≠ 1 := by rw [h2]; norm_num
        rw [if_neg this, if_pos h2]
    rw [h_sum]
    have h_sq : (-1 : ℝ)^2 = 1 := by norm_num
    exact cost (-1) h_sq i j hij
  have cost_vt : ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (v l - t l)| ≤ C * Real.sqrt ((j.val:ℝ) + 1 - i.val) := by
    intro i j hij
    have h_sum : ∑ l ∈ Finset.Icc i j, (v l - t l) =
        ∑ l ∈ Finset.Icc i j, (if (-1 : ℝ)^l.val = 1 then v l - u l else 0) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      dsimp [t]
      rcases neg_one_pow_eq_or ℝ l.val with h1 | h2
      · rw [if_pos h1, if_pos h1]
      · have : (-1 : ℝ)^l.val ≠ 1 := by rw [h2]; norm_num
        rw [if_neg this, if_neg this, sub_self]
    rw [h_sum]
    have h_sq : (1 : ℝ)^2 = 1 := by norm_num
    exact cost 1 h_sq i j hij
  have hG1 : 6400 * C ≤ G := by linarith [pc, pg]
  have h_comm1 : ∀ j : Fin (n+1), (-1 : ℝ)^j.val = 1 → u j = t j := by
    intro j hj
    dsimp [t]
    rw [if_pos hj]
  obtain ⟨z1, hz1, hcomp1⟩ := spring_chain_interval_norm_comparison pn V T u0 t0 smt pc hG1 sep
    (by norm_num) h_comm1 short_tu cost_tu
  have hG2 : 6400 * C ≤ G / 2 := by linarith [pc, pg]
  have h_comm2 : ∀ j : Fin (n+1), (-1 : ℝ)^j.val = -1 → t j = v j := by
    intro j hj
    dsimp [t]
    have : (-1 : ℝ)^j.val ≠ 1 := by rw [hj]; norm_num
    rw [if_neg this]
  obtain ⟨z2, hz2, hcomp2⟩ := spring_chain_interval_norm_comparison pn T W t0 v0 mv pc hG2 sep_t
    (by norm_num) h_comm2 short_vt cost_vt
  refine ⟨z1 * z2, mul_pos hz1 hz2, fun p hp => ?_⟩
  dsimp only
  have h1 := hcomp1 p hp
  have h2 := hcomp2 p hp
  dsimp only at h1 h2
  have h_ring : 192 * C / (G / 2) = 384 * C / G := by ring
  rw [h_ring] at h2
  have h_res := spring_chain_two_parity_interval_norm_algebraic
    (∑ j, V.p j * (p.eval (u j^2))^2)
    (∑ j, W.p j * (p.eval (v j^2))^2)
    (∑ j, T.p j * (p.eval (t j^2))^2)
    z1 z2 C G hz1 pc pg h1 h2
  have : (z1 * z2) * (∑ j, W.p j * (p.eval (v j^2))^2) = (z1 * z2) * ∑ j, W.p j * (p.eval (v j^2))^2 := rfl
  exact h_res
