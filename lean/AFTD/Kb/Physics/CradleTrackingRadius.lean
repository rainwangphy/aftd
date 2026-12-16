import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonantCarrierSelection

/-!
# cradle_tracking_radius

Topic: classical_mechanics   Node: 031b1b89a8fc

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Add two integer ceilings, one from the minimum frequency resolution and one from the slope margin. The latter prevents the tracking radius from becoming too large when the initial mismatch dominates.

For M≥16, 0<X≤1 and UX≥M⁶⁴, choose a positive integer D and a positive radius r with 4(3D+1)+1000≤U/(64M⁴), DX≥M⁵⁶, Dr=M⁶, Mr/X≤M⁻⁴⁰. For every W≥0 with WX²≤16U one has (4+2WMXr)r≤M⁻³⁰.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200

theorem cradle_tracking_radius {M X U : ℝ} (pm : 16 ≤ M) (px : 0 < X)
    (sx : X ≤ 1) (large : M^64 ≤ U*X) :
    ∃ (D : ℕ) (r : ℝ), 1 ≤ D ∧ 0 < r ∧
      4*(3*(D:ℝ)+1)+1000 ≤ U/(64*M^4) ∧
      M^56 ≤ D*X ∧ D*r=M^6 ∧ M*r/X ≤ 1/M^40 ∧
      ∀ W : ℝ, 0 ≤ W → W*X^2 ≤ 16*U → (4+W*(2*(M*X)*r))*r ≤ 1/M^30 := by
  have m1 : 1 ≤ M := by linarith
  have m0 : 0 < M := by linarith
  have pU : 0 < U := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) large) px.le
  let D := ⌈M^56/X⌉₊ + ⌈U/(8192*M^4)⌉₊
  have da : M^56/X ≤ D := by
    unfold D
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
  have db : U/(8192*M^4) ≤ D := by
    unfold D
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  have du : (D:ℝ) < M^56/X+1+(U/(8192*M^4)+1) := by
    unfold D
    rw [Nat.cast_add]
    exact add_lt_add (Nat.ceil_lt_add_one (by positivity)) (Nat.ceil_lt_add_one (by positivity))
  have dx := (div_le_iff₀ px).mp da
  have dp : (0:ℝ) < D := lt_of_lt_of_le (by positivity) da
  let r := M^6/D
  have rp : 0 < r := by unfold r; positivity
  have dr : (D:ℝ)*r=M^6 := mul_div_cancel₀ _ dp.ne'
  have rt : M^50*r ≤ X := by
    apply le_of_mul_le_mul_right _ dp
    rw [mul_assoc,mul_comm r,dr,← pow_add,mul_comm X]
    exact dx
  have ru : U*r ≤ 8192*M^10 := by
    rw [div_le_iff₀ (by positivity)] at db
    have := mul_le_mul_of_nonneg_right db rp.le
    have eq := congrArg (fun z : ℝ => 8192*M^4*z) dr
    linarith only [this,eq]
  refine ⟨D,r,by exact_mod_cast dp,rp,?_,dx,dr,?_,?_⟩
  · have a : M^56/X ≤ U/(8192*M^4) := by
      rw [div_le_div_iff₀ px (by positivity)]
      have g : 8192 ≤ M^4 := (show (8192:ℝ) ≤ 16^4 by norm_num).trans (by gcongr)
      linarith only [large,mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ M^60 by positivity)]
    have b : 100 ≤ M^56/X := by
      rw [le_div_iff₀ px]
      have h : 100 ≤ M^56 := (show (100:ℝ) ≤ 16^2 by norm_num).trans
        ((pow_le_pow_left₀ (by norm_num) pm 2).trans (pow_le_pow_right₀ m1 (by decide)))
      linarith
    rw [show U/(64*M^4)=128*(U/(8192*M^4)) by ring]
    linarith only [a,b,du]
  · rw [div_le_div_iff₀ px (by positivity)]
    linarith only [rt,mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m1
      (show 41 ≤ 50 by decide)) rp.le]
  intro W hw sw
  have e : W*X*r^2*M^50 ≤ 16*U*r := by
    linarith only [mul_le_mul_of_nonneg_left rt (mul_nonneg hw (mul_pos px rp).le),
      mul_le_mul_of_nonneg_right sw rp.le]
  have bd : (4+W*(2*(M*X)*r))*r*M^50 ≤ 4+262144*M^11 := by
    linarith only [rt,sx,mul_le_mul_of_nonneg_right e m0.le,
      mul_le_mul_of_nonneg_right ru m0.le]
  have g : 262148 ≤ M^9 := (show (262148:ℝ) ≤ 16^9 by norm_num).trans (by gcongr)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < M^20 by positivity)
  linarith only [bd,mul_le_mul_of_nonneg_left g (show 0 ≤ M^11 by positivity),
    one_le_pow₀ (n:=11) m1]
