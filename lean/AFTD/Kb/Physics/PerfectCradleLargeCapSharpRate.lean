import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleLengthIndependentGapBudget
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainContrast

/-!
# perfect_cradle_large_cap_sharp_rate

Topic: classical_mechanics   Node: e8d646492f71

Provenance: original. Related work: OP-3551. The inverse construction of arXiv:2008.01685, Sections III–V, realizes prescribed odd gaps. The earlier perfect_cradle_exponential_length_sharp_rate guarantees inverse-gap contrast only up to an exponential length cutoff. This result gives a uniform estimate over all lengths at sufficiently large caps.

For every natural n≥1 and every odd natural D≥10¹⁶⁰, there are n+1 positive masses and n positive spring constants forming a free reflection-symmetric chain whose consecutive frequency gaps are positive odd integers at most D and whose contrast, the larger of the mass and spring maximum-to-minimum ratios, is at most 1+4·10¹⁶⁰/D.
-/

open Finset

theorem perfect_cradle_large_cap_sharp_rate {n D : ℕ} (hn : 1 ≤ n)
    (hd : 10^160 ≤ D) (odd : Odd D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1+(4*10^160)/(D:ℝ) := by
  let H := D/10^160
  let Q := H.sqrt
  have h : 0 < H := by unfold H;omega
  have q : 1 ≤ Q := Nat.sqrt_pos.mpr h
  have dp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0<D)
  have big : 10^160*Q^2 ≤ D := by
    have a : Q^2 ≤ H := Nat.sqrt_le' H
    have b : 10^160*H ≤ D := by unfold H;omega
    omega
  obtain ⟨m,k,c,r⟩ := perfect_cradle_length_independent_gap_budget hn q odd big
  have u : H < (Q+1)^2 := Nat.lt_succ_sqrt' H
  have v : H < 4*Q^2 := by nlinarith
  have f : D ≤ 4*10^160*Q^2 := by
    have : D < 10^160*(H+1) := by unfold H;omega
    omega
  refine ⟨m,k,c,r.trans (add_le_add_right ?_ 1)⟩
  rw [div_le_div_iff₀ (by positivity) dp,one_mul]
  exact_mod_cast f
