import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingComplexEnvelope
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.Tcs.SkiBiddingDisjointBandBudget
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M

/-!
# ski_bidding_sharp_gap_lower

Topic: online_algorithms   Node: d793683972fa

Provenance: original. Related work: Related work for OP-3623, arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. AFTD conjecture OP-3623, lower-bound direction. The source gives rates with no sharp leading constants. AFTD multislope_ski_rental_cubic_perron_gap gave only a small positive constant in the ski recurrence.

For every real B below 64 π² (log 2)² and all sufficiently large natural n, both 9 n² (3−ski_bidding_max_radius true n)³ and n² (4−ski_bidding_max_radius false n)³ are strictly greater than B.
-/

namespace SharpSki
open Real Filter Topology
set_option maxHeartbeats 1200000

lemma eventual_lower (ski : Bool) {B : ℝ} (hB : B < (8*π*log 2*factor ski)^2) :
    ∀ᶠ n : ℕ in atTop, B < (n:ℝ)^2*(c ski+2-ski_bidding_max_radius ski n)^3 := by
  have p : 0 < 8*π*log 2*factor ski := by
    have pl : 0 < log 2 := log_pos (by norm_num)
    have pf : 0 < factor ski := by cases ski <;> norm_num [factor]
    positivity
  obtain ⟨K,pk,bk,hk⟩ := exists_pow_btwn (by decide : (2:ℕ) ≠ 0) hB (by positivity)
  obtain ⟨M,km,hM⟩ := exists_between ((sq_lt_sq₀ pk.le p.le).mp hk)
  have w : ∀ᶠ t in 𝓝 (0:ℝ), 1 < radius ski t :=
    continuousAt_const.eventually_lt (cr ski) (by unfold radius;linarith [cp ski])
  obtain ⟨δ,pδ,near⟩ := Metric.eventually_nhds_iff.mp
    (w.and (eventually_nhdsWithin_iff.mp (ski_bidding_scaled_row_lower ski M hM)))
  obtain ⟨N,hN⟩ := exists_nat_gt (M/δ^3)
  filter_upwards [eventually_gt_atTop N] with n hn
  have hn0 : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn0
  have e : M/δ^3 < n := hN.trans (by exact_mod_cast hn)
  have v : M/n < δ^3 := (div_lt_iff₀ pn).mpr (by linarith [(div_lt_iff₀ (by positivity : 0<δ^3)).mp e])
  have pm := pk.trans km
  obtain ⟨t,pt,kt,tm⟩ := exists_pow_btwn (by decide : (3:ℕ) ≠ 0)
    (div_lt_div_of_pos_right km pn) (div_pos pm pn)
  have td := (pow_lt_pow_iff_left₀ pt.le pδ.le (by decide : (3:ℕ) ≠ 0)).mp (tm.trans v)
  obtain ⟨r1,hh⟩ := near (y:=t) (by simpa [Real.dist_eq,abs_of_pos pt] using td)
  have upper : ski_bidding_max_radius ski n ≤ radius ski t := by
    unfold ski_bidding_max_radius
    apply Real.sSup_le _ (by linarith)
    rintro _ ⟨p,q,z,d,h,A,mode,rfl⟩
    by_contra! z1
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨a,an,ar,aa,ab⟩ := ski_bidding_complex_envelope mode r1 z1.le
      have bad := hh pt a ar aa ab
      rw [an] at bad
      have w1 := (lt_div_iff₀ pn).mp tm
      push_cast at w1
      linarith [pow_pos pt 3]
  have gap : t^2 ≤ c ski+2-ski_bidding_max_radius ski n := by
    unfold radius at upper
    linarith
  have kt1 : K < (n:ℝ)*t^3 := by linarith [(div_lt_iff₀ pn).mp kt]
  calc
    B < K^2 := bk
    _ < ((n:ℝ)*t^3)^2 := (sq_lt_sq₀ pk.le (by positivity)).mpr kt1
    _ = (n:ℝ)^2*(t^2)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) gap _) (sq_nonneg _)
end SharpSki

open Filter in
theorem ski_bidding_sharp_gap_lower (B : ℝ) (hb : B < 64 * Real.pi^2 * (Real.log 2)^2) :
    ∀ᶠ n : ℕ in atTop,
      B < 9 * (n : ℝ)^2 * (3 - ski_bidding_max_radius true n)^3 ∧
      B < (n : ℝ)^2 * (4 - ski_bidding_max_radius false n)^3 := by
  have h := SharpSki.eventual_lower true (B:=B/9)
    (by norm_num [SharpSki.factor];linarith)
  have g := SharpSki.eventual_lower false (B:=B)
    (by norm_num [SharpSki.factor];linarith)
  filter_upwards [h,g] with n a b
  norm_num [SharpSki.c] at a b
  exact ⟨by linarith only [a],b⟩
