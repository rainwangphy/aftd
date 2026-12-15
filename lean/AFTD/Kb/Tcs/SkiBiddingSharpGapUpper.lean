import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingSmallGapTables
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.GameTheoryEconomics.Game
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# ski_bidding_sharp_gap_upper

Topic: online_algorithms   Node: c7b8b25d6495

Provenance: helper lemma. OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A step in the aligned construction for the sharp deficit.

For every B above 64π²(log 2)², both cubed deficits normalized by 9n² for ski and n² for bidding are eventually below B.
-/

namespace SkiWin.Game
open Real Filter Topology SharpSki
noncomputable section
set_option maxHeartbeats 1600000
lemma upper (s : Bool) {B : ℝ} (hB : (8*π*log 2*factor s)^2 < B) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2*(SharpSki.c s+2-ski_bidding_max_radius s n)^3 < B := by
  have p : 0 < 8*π*log 2*factor s := by
    have pl : 0 < log 2 := log_pos (by norm_num)
    have pf : 0 < factor s := by linarith [(beta0 s).2]
    positivity
  obtain ⟨K,pk,bk,hk⟩ := exists_pow_btwn (by decide : (2:ℕ) ≠ 0) hB
    (lt_trans (by positivity) hB)
  obtain ⟨M,hm,mk⟩ := exists_between ((sq_lt_sq₀ p.le pk.le).mp bk)
  have pm := p.trans hm
  obtain ⟨d,pd,near⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ski_bidding_small_gap_tables s hm))
  obtain ⟨N,hN⟩ := exists_nat_gt (K/d^3)
  filter_upwards [eventually_gt_atTop N] with n hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : K/d^3 < n := hN.trans (by exact_mod_cast hn)
  have v : K/n < d^3 := (div_lt_iff₀ pn).mpr (by linarith [(div_lt_iff₀ (by positivity : 0<d^3)).mp e])
  obtain ⟨t,pt,mt,tk⟩ := exists_pow_btwn (by decide : (3:ℕ) ≠ 0)
    (div_lt_div_of_pos_right mk pn) (div_pos pk pn)
  have td := (pow_lt_pow_iff_left₀ pt.le pd.le (by decide : (3:ℕ) ≠ 0)).mp (tk.trans v)
  have ma : M ≤ (n:ℝ)*t^3 := by linarith [(div_lt_iff₀ pn).mp mt]
  have b := near (y:=t) (by simpa [Real.dist_eq,abs_of_pos pt] using td) pt n ma
  have gap : SharpSki.c s+2-ski_bidding_max_radius s n ≤ t^2 := by unfold radius at b;linarith
  have kt : (n:ℝ)*t^3 < K := by linarith [(lt_div_iff₀ pn).mp tk]
  calc
    _ ≤ (n:ℝ)^2*(t^2)^3 := mul_le_mul_of_nonneg_left
      (Odd.strictMono_pow (by decide : Odd 3) |>.monotone gap) (sq_nonneg _)
    _ = ((n:ℝ)*t^3)^2 := by ring
    _ < K^2 := (sq_lt_sq₀ (by positivity) pk.le).mpr kt
    _ < _ := hk

end
end SkiWin.Game

open Filter in
theorem ski_bidding_sharp_gap_upper (B : ℝ) (hb : 64 * Real.pi^2 * (Real.log 2)^2 < B) :
    ∀ᶠ n : ℕ in atTop,
      9 * (n : ℝ)^2 * (3 - ski_bidding_max_radius true n)^3 < B ∧
      (n : ℝ)^2 * (4 - ski_bidding_max_radius false n)^3 < B := by
  have h := SkiWin.Game.upper true (B:=B/9)
    (by norm_num [SharpSki.factor];linarith)
  have g := SkiWin.Game.upper false (B:=B)
    (by norm_num [SharpSki.factor];linarith)
  filter_upwards [h,g] with n a b
  norm_num [SharpSki.c] at a b
  exact ⟨by linarith only [a],b⟩
