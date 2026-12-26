import AFTD.Prelude

/-!
# condorcet_clock_height_obstruction

Topic: social_choice   Node: 21792eabd7a7

Provenance: helper lemma. OP-4157, IN-2832. A bound on the height-capped clock construction for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/s2832/elect/README.md and experiments 80420, 80460.

Conditional integral obstruction for disjoint trees of depth 1 through 50000. Use primary masses m starting at least .48, retentions p and the stated lower credit inequalities. On [0,.08] assume the displayed survival, readiness and inherited ring density inequalities with readiness u, survival a, live contribution w before retention and inherited density f. Then .50015 plus one fifth of the residual discard probability times the four-child blank probability, minus half the integrated inherited density at the final level, is strictly below half. This tests uniform tie breaking at height d−1 under the given inequalities.
-/

open MeasureTheory Set in
theorem condorcet_clock_height_obstruction
    (d : ℕ) (pos : 1 ≤ d) (depth : d ≤ 50000)
    (m p : ℕ → ℝ) (a u w f : ℕ → ℝ → ℝ)
    (seed : 12/25 ≤ m 0)
    (cal : ∀ i < d, m i ≤ 1 ∧ m (i+1) ≤ p i ∧
      1/2 ≤ m (i+1) + 249/1000*(1-m i)^4)
    (ready : ∀ t ∈ Icc (0:ℝ) (2/25), 1/5 ≤ u 0 t ∧ f 0 t = u 0 t)
    (step : ∀ i < d, ∀ t ∈ Icc (0:ℝ) (2/25),
      23/25 ≤ a i t ∧ u i t ≤ a i t ∧
      99999/100000 * (a i t ^4 - (a i t - u i t)^4) ≤ w i t ∧
      p i * w i t ≤ u (i+1) t ∧ u (i+1) t ≤ p i * (w i t + 1/1000000) ∧
      p i * (99999/100000) * w i t * f i t ≤ f (i+1) t * u i t)
    (intg : IntervalIntegrable (f d) volume 0 (2/25)) :
    10003/20000 + max 0 (751/1000 - p (d-1)) * (1-m (d-1))^4/5 -
      (∫ t in (0:ℝ)..2/25, f d t)/2 < 1/2 := by
  have primary (i : ℕ) (hi : i ≤ d) : 12/25 ≤ m i := by
    induction i with
    | zero => exact seed
    | succ i ih =>
      obtain ⟨le,_,h⟩ := cal i hi
      have q := pow_le_pow_left₀ (sub_nonneg.mpr le)
        (sub_le_sub_left (ih (by omega)) (1:ℝ)) 4
      linarith only [q,h]
  have retained (i : ℕ) (hi : i < d) : 12/25 ≤ p i :=
    (primary (i+1) hi).trans (cal i hi).2.1
  have live (i : ℕ) (hi : i ≤ d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2/25)) :
      1/5 ≤ u i t ∧ (999987/1000000 : ℝ)^i * u i t ≤ f i t := by
    induction i with
    | zero =>
      obtain ⟨r,e⟩ := ready t ht
      exact ⟨r,by rw [pow_zero,one_mul,e]⟩
    | succ i ih =>
      obtain ⟨us,fs⟩ := ih (by omega)
      obtain ⟨al,au,wl,ul,ub,fl⟩ := step i hi t ht
      have pl := retained i hi
      have pn : 0 ≤ p i := by linarith only [pl]
      have q := pow_le_pow_left₀ (sub_nonneg.mpr au)
        (sub_le_sub_left us (a i t)) 4
      have z : 0 ≤ a i t - 23/25 := by linarith only [al]
      have gain : (11/25:ℝ) ≤ w i t := by
        linarith only [wl,q,z,sq_nonneg (a i t - 23/25),pow_nonneg z 3]
      have wn : 0 ≤ w i t := by linarith only [gain]
      constructor
      · linarith only [ul,mul_le_mul pl gain (by norm_num) pn]
      · have ratio : (999987/1000000:ℝ) * (w i t + 1/1000000) ≤
            99999/100000 * w i t := by linarith only [gain]
        have up : (0:ℝ) < u i t := by linarith only [us]
        apply le_of_mul_le_mul_right _ up
        rw [pow_succ]
        calc
          _ ≤ (999987/1000000:ℝ)^i * (999987/1000000) *
                (p i * (w i t + 1/1000000)) * u i t := by gcongr
          _ = p i * (999987/1000000 * (w i t + 1/1000000)) *
                ((999987/1000000)^i * u i t) := by ring
          _ ≤ p i * (99999/100000 * w i t) * f i t := by gcongr
          _ ≤ _ := by rw [← mul_assoc (p i)]; exact fl
  have rate : (1-3125*(13/1000000:ℝ))^16 ≤ (999987/1000000:ℝ)^d := by
    have r : 1-3125*(13/1000000:ℝ) ≤ (999987/1000000:ℝ)^3125 := by
      have z := one_add_mul_le_pow (show (-2:ℝ) ≤ -(13/1000000) by norm_num) 3125
      rw [show (1:ℝ)+ -(13/1000000) = 999987/1000000 by norm_num] at z
      rw [sub_eq_add_neg, ← mul_neg]
      exact_mod_cast z
    calc
      _ ≤ ((999987/1000000:ℝ)^3125)^16 := pow_le_pow_left₀ (by norm_num) r _
      _ = (999987/1000000:ℝ)^50000 := (pow_mul _ 3125 16).symm
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) depth
  have point (t : ℝ) (ht : t ∈ Icc (0:ℝ) (2/25)) : 103/1000 ≤ f d t := by
    obtain ⟨us,fs⟩ := live d le_rfl t ht
    have g := mul_le_mul rate us (by norm_num) (by positivity)
    exact le_trans (by norm_num) (g.trans fs)
  have mass := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 2/25)
    (intervalIntegrable_const (c := (103/1000:ℝ))) intg point
  rw [intervalIntegral.integral_const,smul_eq_mul] at mass
  have last : d-1 < d := by omega
  have pr := retained (d-1) last
  have e : max (0:ℝ) (751/1000 - p (d-1)) ≤ 271/1000 :=
    max_le (by norm_num) (by linarith only [pr])
  have b := pow_le_pow_left₀ (sub_nonneg.mpr (cal (d-1) last).1)
    (sub_le_sub_left (primary (d-1) last.le) (1:ℝ)) 4
  linarith only [mass,mul_le_mul e b (by positivity) (by norm_num)]
