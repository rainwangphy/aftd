import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrialWeightTails

/-!
# cradle_trial_shifted_weight_bounds

Topic: classical_mechanics   Node: bc721c1e5968

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Multiply out the rational inequalities after using S/n in [1/2,2]. On the initial segment use SY≤10^6 J. For high nodes absorb K using 64KJ≤S and Y≥1/2. Elsewhere use SY≥j/40.

Assume n/2≤S≤2n, 1≤J≤2N with n,N positive, K≥1, 64KJ≤S, and 0≤w/16≤z≤16w at every index. On H take Y≥1/2. Outside H suppose SYⱼ≥j/40 and 1/1000≤nwⱼ≤64. Through index N suppose the indices lie outside H with SYⱼ≤10⁶J. Then Zⱼ=(J/S)zⱼ/(Yⱼ²+(J/S)²) is nonnegative, at least 1/(10²⁰N) through index N, at most wⱼ/K on H, and at most 10⁸J/(J²+j²) off H.
-/

open Finset
set_option maxHeartbeats 1400000
namespace CradleTrialScale
variable {n S J j Y z X w K : ℝ}

lemma lower (pn : 0 < n) (ps : n/2 ≤ S) (pj : 0 < J)
    (sy : 0 ≤ Y) (bound : S*Y ≤ 10^6*J) (pw : 1/1000 ≤ n*w) (pz : w/16 ≤ z) :
    1/(10^18*J) ≤ (J/S)*z/(Y^2+(J/S)^2) := by
  have sp : 0 < S := by linarith
  have wp : 0 < w := pos_of_mul_pos_right (by linarith : 0 < n*w) pn.le
  have zp : 0 < z := by linarith
  have h : 1/32000 ≤ S*z := by
    linarith only [pw,mul_le_mul_of_nonneg_left pz pn.le,mul_le_mul_of_nonneg_right ps zp.le]
  have sq := pow_le_pow_left₀ (mul_nonneg sp.le sy) bound 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [sq,mul_le_mul_of_nonneg_right h (sq_nonneg J),sq_nonneg J]

lemma upper (pn : 0 < n) (ps : 0 < S) (hs : S ≤ 2*n) (pj : 0 < J)
    (pp : 0 ≤ j) (bound : j/40 ≤ S*Y) (hw : n*w ≤ 64) (hz : z ≤ 16*w)
    (pz : 0 ≤ z) :
    (J/S)*z/(Y^2+(J/S)^2) ≤ 10^8*J/(J^2+j^2) := by
  have h : S*z ≤ 2048 := by
    linarith only [hw,mul_le_mul_of_nonneg_left hz pn.le,mul_le_mul_of_nonneg_right hs pz]
  have sq := pow_le_pow_left₀ (by positivity) bound 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [sq,mul_le_mul_of_nonneg_right h (sq_nonneg J),
    mul_le_mul_of_nonneg_right h (sq_nonneg j),sq_nonneg J,sq_nonneg j]

lemma high (px : 0 < X) (pk : 1 ≤ K) (sm : 64*K*X ≤ 1) (py : 1/2 ≤ Y)
    (pw : 0 ≤ w) (hz : z ≤ 16*w) :
    X*z/(Y^2+X^2) ≤ w/K := by
  have kp : 0 < K := by linarith
  have yp : 1/4 ≤ Y^2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right sm pw, mul_le_mul_of_nonneg_right yp pw,
    mul_nonneg pw (sq_nonneg X),mul_le_mul_of_nonneg_left hz (mul_pos px kp).le]
end CradleTrialScale

theorem cradle_trial_shifted_weight_bounds {n N : ℕ} {S J K : ℝ}
    (pn : 1 ≤ n) (ps : (n:ℝ)/2 ≤ S) (hs : S ≤ 2*n) (pj : 1 ≤ J)
    (pk : 1 ≤ K) (sm : 64*K*(J/S) ≤ 1)
    (pN : 1 ≤ N) (hN : J ≤ 2*N)
    (Y w z : Fin (n+1) → ℝ) (H : Finset (Fin (n+1)))
    (pw : ∀ j, 0 ≤ w j) (cmp : ∀ j, w j/16 ≤ z j ∧ z j ≤ 16*w j)
    (pref : ∀ j : Fin (n+1), j.val ≤ N → j ∉ H ∧ S*Y j ≤ 10^6*J)
    (high : ∀ j ∈ H, 1/2 ≤ Y j)
    (low : ∀ j ∉ H, (j.val:ℝ)/40 ≤ S*Y j ∧
      1/1000 ≤ n*w j ∧ n*w j ≤ 64) :
    let Z := fun j => (J/S)*z j/(Y j^2+(J/S)^2)
    (∀ j, 0 ≤ Z j) ∧ (∀ j : Fin (n+1), j.val ≤ N → 1/(10^20*(N:ℝ)) ≤ Z j) ∧
    (∀ j ∈ H, Z j ≤ w j/K) ∧
    (∀ j ∉ H, Z j ≤ 10^8*J/(J^2+(j.val:ℝ)^2)) := by
  intro Z
  have np : (0:ℝ)<n := by exact_mod_cast pn
  have sp : 0 < S := by linarith
  have jp : 0 < J := by linarith
  have pz (j) : 0 ≤ z j := (div_nonneg (pw _) (by norm_num : (0:ℝ)≤16)).trans (cmp j).1
  refine ⟨fun j => div_nonneg (mul_nonneg (by positivity) (pz j)) (by positivity),?_,?_,?_⟩
  · intro j hj
    obtain ⟨u,v⟩ := pref j hj
    obtain ⟨r,b,_⟩ := low j u
    have py : 0 ≤ Y j := nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ j.val/40).trans r) sp
    apply le_trans _ (CradleTrialScale.lower np ps jp py v b (cmp j).1)
    apply one_div_le_one_div_of_le (by positivity)
    have nn : (1:ℝ) ≤ N := by exact_mod_cast pN
    linarith
  · exact fun j hj => CradleTrialScale.high (by positivity) pk sm (high j hj) (pw j) (cmp j).2
  intro j hj
  obtain ⟨r,_,b⟩ := low j hj
  exact CradleTrialScale.upper np sp hs jp (by positivity) r b (cmp j).2 (pz j)
