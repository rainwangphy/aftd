import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleAdditiveGapBudget
import AFTD.Kb.Physics.PerfectCradleLinearGapBudget
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast

/-!
# perfect_cradle_exponential_length_sharp_rate

Topic: classical_mechanics   Node: 56364f26ebdb

Provenance: original. Related work: OP-3551. AFTD question extending the inverse design in arXiv:2008.01685, Sections III–V, to simultaneous uniformity of masses and springs. Exponential length range of the upper bound.

For every natural n≥1 and odd natural gap cap D≥3 satisfying n+1≤2^⌊D/10²⁹⌋, there are n+1 positive masses and n positive spring constants forming a free reflection-symmetric chain whose successive frequency gaps are positive odd integers at most D, and whose contrast, the larger of the maximum-to-minimum mass and spring ratios, is at most 1+4·10²⁷/D.
-/

set_option maxHeartbeats 2000000

theorem perfect_cradle_exponential_length_sharp_rate {n D : ℕ} (hn : 1 ≤ n)
    (hd : 3 ≤ D) (odd : Odd D) (len : n+1 ≤ 2^(D/10^29)) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+(4*10^27)/(D:ℝ) := by
  let Y := D/10^29
  let H := D/10^27
  have y : 1 ≤ Y := by
    by_contra! z
    change n+1 ≤ 2^Y at len
    rw [show Y=0 by omega,pow_zero] at len
    omega
  have dp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0<D)
  by_cases sy : Y < 3
  · have p : 10^13*((n:ℝ)+1) ≤ D := by
      have l := len.trans (Nat.pow_le_pow_right (by decide : 0<2) (show Y ≤ 2 by omega))
      norm_num at l
      have a : 10^13*(n+1) ≤ D := by unfold Y at y;omega
      exact_mod_cast a
    obtain ⟨m,k,c,r⟩ := perfect_cradle_linear_gap_budget n D hn p
    refine ⟨m,k,c,r.trans (add_le_add_right ?_ 1)⟩
    exact div_le_div_of_nonneg_right (by norm_num) dp.le
  have w : D ≤ 10^29*2^Y := by
    have h : Y < 2^Y := Y.lt_two_pow_self
    unfold Y at h ⊢
    omega
  have room : 8*(n+1)*(n*D)^2 ≤ 2^H := by
    calc
      _ ≤ 8*2^Y*(2^Y*(10^29*2^Y))^2 := by
        have l : n ≤ 2^Y := (Nat.le_succ _).trans len
        gcongr
      _ = 8*10^58*(2^Y)^5 := by ring
      _ ≤ 2^200*(2^Y)^5 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(200+Y*5) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold H Y;unfold Y at sy;omega)
  let Q := H.sqrt
  have h : 0 < H := by unfold H;unfold Y at y;omega
  have q : 1 ≤ Q := Nat.sqrt_pos.mpr h
  have big : 10^26*(Q^2+H+1) ≤ D := by
    have a : Q^2 ≤ H := Nat.sqrt_le' H
    have b : 10^27*H ≤ D := by unfold H;omega
    omega
  obtain ⟨m,k,c,r⟩ := perfect_cradle_additive_gap_budget hn q odd big room
  have u : H < (Q+1)^2 := Nat.lt_succ_sqrt' H
  have v : H < 4*Q^2 := by nlinarith
  have f : D ≤ 4*10^27*Q^2 := by
    have : D < 10^27*(H+1) := by unfold H;omega
    omega
  refine ⟨m,k,c,r.trans (add_le_add_right ?_ 1)⟩
  rw [div_le_div_iff₀ (by positivity) dp,one_mul]
  exact_mod_cast f
