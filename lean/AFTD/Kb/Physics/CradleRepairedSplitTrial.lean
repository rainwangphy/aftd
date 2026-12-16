import AFTD.Prelude
import AFTD.Kb.Physics.CradleRepairedSubsetEnergy
import AFTD.Kb.Physics.CradleRepairedWaveFit
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_repaired_split_trial

Topic: classical_mechanics   Node: 96158a51ebc6

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the same real cardinal coefficients in the full residual and in the direct correction. Rotate the complex estimate independently at each sample and project to the real line. Sum the pointwise synthesis errors using the fourth-root mass bound. On the direct side apply the subset estimate after suppressing the central coefficient.

Put K=2M+1, M≥1. Let |a|,|bⱼ−j|≤e≤10⁻⁸ for |j|≤M. There are real coefficients c with (1+|j|)³(cⱼ−[j=0])⁴≤(10000e)⁴. On any L≥K² samples with the interval discrepancy and sparse repairs of cradle_repaired_wave_fit, use arbitrary phases θ and repaired values v. Let p approximate cos(θ+2πav) to e/K, and Zⱼ approximate cos(θ+2πbⱼv) to 1/K, with error e/K required for j=0. The sum of squares of p−∑cⱼZⱼ is at most 10²²e²L/√K. For any weights |wⱼ|≤1 with w₀=0 the sum of squares of ∑wⱼcⱼZⱼ is at most 10¹⁸e²L.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3600
namespace CradleSplit
open CradleFit CradleCard Real
noncomputable section
def signal (θ a v : ℝ) := cos (θ + 2*π*a*v)

def row (M : ℕ) (c b : ℤ → ℝ) (v : ℝ) := ∑ j ∈ J M, (c j:ℂ)*E (b j*v)

lemma project {M : ℕ} (c b : ℤ → ℝ) (σ a v θ : ℝ) :
    |σ*signal θ a v - ∑ j ∈ J M, c j*signal θ (b j) v| ≤
    ‖(σ:ℂ)*E (a*v) - row M c b v‖ := by
  let z := Complex.exp ((θ:ℂ)*Complex.I)
  have un : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I θ
  have eq (u f : ℝ) : (z*((u:ℂ)*E (f*v))).re = u*signal θ f v := by
    have e : z*E (f*v) = Complex.exp (↑(θ+2*π*f*v)*Complex.I) := by
      unfold z E
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_left_comm,e,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    rfl
  have h := Complex.abs_re_le_norm (z*((σ:ℂ)*E (a*v)-row M c b v))
  rw [norm_mul,un,one_mul,mul_sub,Complex.sub_re,eq] at h
  unfold row at h ⊢
  simpa only [Finset.mul_sum,Complex.re_sum,eq] using h

lemma error {M : ℕ} {e σ : ℝ} (pe : 0 ≤ e) (se : e ≤ 1) (ss : |σ| ≤ 1)
    (c Z F : ℤ → ℝ) (hc : ∀ j ∈ J M,
      (1+|(j:ℝ)|)^3*(c j - if j=0 then σ else 0)^4 ≤ (10000*e)^4)
    (hz : ∀ j ∈ J M, |Z j-F j| ≤ (if j=0 then e else 1)/K M) :
    |(∑ j ∈ J M, c j*Z j) - ∑ j ∈ J M, c j*F j| ≤
      100000*e/Real.sqrt (K M) := by
  let u := fun j : ℤ => c j - if j=0 then σ else 0
  have pk := kp M
  have elem (j : ℤ) (hj : j ∈ J M) :
      |c j*Z j-c j*F j| ≤ (|u j| + if j=0 then e else 0)/K M := by
    rw [←mul_sub,abs_mul]
    apply (mul_le_mul_of_nonneg_left (hz j hj) (abs_nonneg _)).trans
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ pk.le
    by_cases he : j=0
    · subst j
      simp only [u,if_true]
      have d := abs_sub_abs_le_abs_sub (c 0) σ
      linarith only [d,ss,mul_le_mul_of_nonneg_right se (abs_nonneg (c 0-σ)),
        mul_le_mul_of_nonneg_right d pe,mul_le_mul_of_nonneg_right ss pe]
    · simp [u,he]
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum elem).trans
  rw [←sum_div,sum_add_distrib,sum_ite_eq' _ 0,if_pos (zi M)]
  have hm : ∑ j ∈ J M, |u j| ≤ 8*(10000*e)*CradleSample.root ((M:ℝ)+1) :=
    CradleSample.mass (by positivity) u hc
  have k1 : 1 ≤ K M := by unfold K;linarith
  have r1 := Real.one_le_sqrt.mpr k1
  have sr := Real.sq_sqrt pk.le
  have r : CradleSample.root ((M:ℝ)+1) ≤ √(K M) := by
    unfold CradleSample.root
    exact Real.sqrt_le_sqrt ((Real.sqrt_le_sqrt (show (M:ℝ)+1 ≤ K M by unfold K;linarith)).trans
      (by nlinarith))
  have w : ∑ j ∈ J M, |u j| + e ≤ 100000*e*√(K M) := by
    linarith only [hm,mul_le_mul_of_nonneg_left r pe,
      mul_le_mul_of_nonneg_left r1 pe,pe]
  rw [div_le_div_iff₀ pk (Real.sqrt_pos.mpr pk)]
  apply (mul_le_mul_of_nonneg_right w (Real.sqrt_nonneg _)).trans
  rw [mul_assoc,Real.mul_self_sqrt pk.le]

lemma point {M : ℕ} {e σ a v θ p : ℝ} (pe : 0 ≤ e) (se : e ≤ 1) (ss : |σ| ≤ 1)
    (c b Z : ℤ → ℝ) (hc : ∀ j ∈ J M,
      (1+|(j:ℝ)|)^3*(c j - if j=0 then σ else 0)^4 ≤ (10000*e)^4)
    (hp : |p-σ*signal θ a v| ≤ e/K M)
    (hz : ∀ j ∈ J M, |Z j-signal θ (b j) v| ≤ (if j=0 then e else 1)/K M) :
    (p - ∑ j ∈ J M, c j*Z j)^2 ≤
    2*‖(σ:ℂ)*E (a*v) - row M c b v‖^2 + 10^12*e^2/K M := by
  have pk := kp M
  have r0 := Real.sqrt_pos.mpr pk
  have r1 := Real.one_le_sqrt.mpr (show 1 ≤ K M by unfold K;linarith)
  have sr := Real.sq_sqrt pk.le
  have h1 := hp.trans (div_le_div_of_nonneg_left pe r0 (by nlinarith))
  let x := ∑ j ∈ J M, c j*Z j
  let y := ∑ j ∈ J M, c j*signal θ (b j) v
  let B := ‖(σ:ℂ)*E (a*v) - row M c b v‖
  have h2 : |σ*signal θ a v-y| ≤ B := project c b σ a v θ
  have h3 : |x-y| ≤ 100000*e/√(K M) := error pe se ss c Z _ hc hz
  have h : |p-x| ≤ B + (200000*e)/√(K M) := by
    have hm := (abs_sub_le p (σ*signal θ a v) x).trans (add_le_add h1
      ((abs_sub_le _ y _).trans (add_le_add h2 (show |y-x| ≤ 100000*e/√(K M) by rwa [abs_sub_comm]))))
    apply hm.trans
    rw [show e/√(K M)+(B+100000*e/√(K M))=B+100001*e/√(K M) by ring]
    gcongr
    norm_num
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  have hm := sq_nonneg (B-(200000*e)/√(K M))
  have hh : (p-x)^2 ≤ 2*B^2 + 2*((200000*e)/√(K M))^2 := by linarith only [hs,hm]
  rw [div_pow,sr,mul_pow,←mul_div_assoc] at hh
  exact hh.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right
    (by linarith only [sq_nonneg e]) pk.le))

end
end CradleSplit
open CradleSplit

theorem cradle_repaired_split_trial {M : ℕ} {e a : ℝ}
    (pM : 1 ≤ M) (pe : 0 ≤ e) (se : e ≤ 1/10^8) (sa : |a| ≤ e)
    (b : ℤ → ℝ) (sb : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), |b j-(j:ℝ)| ≤ e) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    ∃ c : ℤ → ℝ,
      (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4) ∧
      ∀ (S : Finset ℕ) (d v θ p : ℕ → ℝ) (Z : ℕ → ℤ → ℝ),
        let L := (S.card:ℝ)
        K^2 ≤ L → (∀ k ∈ S, -1/2 ≤ d k ∧ d k < 1/2) →
        (∀ k ∈ S, |v k| ≤ 3/2) →
        ((S.filter (fun k => v k ≠ d k)).card:ℝ) ≤ 4004*Real.sqrt L →
        (∀ x y : ℝ, -1/2 ≤ x → x ≤ y → y ≤ 1/2 →
          |((S.filter (fun k => x ≤ d k ∧ d k < y)).card:ℝ) -
            (y-x)*L| ≤ 1000*Real.sqrt L) →
        (∀ k ∈ S, |p k-Real.cos (θ k+2*Real.pi*a*v k)| ≤ e/K) →
        (∀ k ∈ S, ∀ j ∈ J, |Z k j-Real.cos (θ k+2*Real.pi*b j*v k)| ≤
          (if j=0 then e else 1)/K) →
        (∑ k ∈ S, (p k-∑ j ∈ J, c j*Z k j)^2) ≤ 10^22*e^2*L/Real.sqrt K ∧
        ∀ w : ℤ → ℝ, w 0=0 → (∀ j ∈ J, |w j| ≤ 1) →
          (∑ k ∈ S, (∑ j ∈ J, (w j*c j)*Z k j)^2) ≤ 10^18*e^2*L := by
  intro K J
  obtain ⟨c,hc,fit⟩ := cradle_repaired_wave_fit pM pe se sa b sb
  refine ⟨c,hc,?_⟩
  intro S d v θ p Z L hl hd hv he hcnt hp hz
  have pk : 0 < K := by unfold K;positivity
  have k1 : 1 ≤ K := by unfold K;linarith
  have r1 := Real.one_le_sqrt.mpr k1
  have pr := Real.sqrt_pos.mpr pk
  have sr := Real.sq_sqrt pk.le
  have le : e ≤ 1 := by linarith
  have pl : 0 ≤ L := by positivity
  have aux : 0 ≤ e^2*L := by positivity
  constructor
  · have h (k) (hk : k ∈ S) :
        (p k - ∑ j ∈ J, c j*Z k j)^2 ≤
          2*‖CradleFit.E (a*v k)-row M c b (v k)‖^2+10^12*e^2/K := by
      have yp : |p k-1*signal (θ k) a (v k)| ≤ e/K := by rw [one_mul];exact hp k hk
      simpa only [J,K,CradleFit.J,CradleCard.I,CradleCard.K,Complex.ofReal_one,one_mul] using
        point (M:=M) pe le (σ:=1) (by norm_num) c b (Z k) hc yp (hz k hk)
    have hm := sum_le_sum h
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hm
    have hfit : (∑ k ∈ S, ‖CradleFit.E (a*v k)-row M c b (v k)‖^2) ≤
        10^21*e^2*L/Real.sqrt K := fit S d v hl hd hv he hcnt
    apply hm.trans
    change 2*_ + L*_ ≤ _
    apply (add_le_add (mul_le_mul_of_nonneg_left hfit (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (show 0 ≤ 10^12*e^2 by positivity) pr (by nlinarith : Real.sqrt K ≤ K)) pl)).trans
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [aux]) pr.le
  intro w wz sw
  let u := fun j => w j*c j
  have hu (j : ℤ) (hj : j ∈ J) : (1+|(j:ℝ)|)^3*(u j)^4 ≤ (10000*e)^4 := by
    by_cases h : j=0
    · norm_num [h,u,wz]
      positivity
    have hi := hc j hj
    rw [if_neg h,sub_zero] at hi
    apply le_trans _ hi
    unfold u
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (by rw [←Even.pow_abs (by decide : Even 4)]
          exact pow_le_one₀ (abs_nonneg _) (sw j hj))) (by positivity)
  have h (k) (hk : k ∈ S) :
      (∑ j ∈ J, u j*Z k j)^2 ≤ 2*‖row M u b (v k)‖^2+10^12*e^2/K := by
    have yp : |0-0*signal (θ k) a (v k)| ≤ e/K := by simp;positivity
    have hu' (j : ℤ) (hj : j ∈ J) : (1+|(j:ℝ)|)^3*
        (u j-if j=0 then 0 else 0)^4 ≤ (10000*e)^4 := by simpa using hu j hj
    simpa only [J,K,CradleFit.J,CradleCard.I,CradleCard.K,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,neg_sq] using
      point (M:=M) pe le (σ:=0) (by norm_num) u b (Z k) hu' yp (hz k hk)
  have hm := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hm
  have sub : (∑ k ∈ S, ‖row M u b (v k)‖^2) ≤ 10^9*(10000*e)^2*L :=
    cradle_repaired_subset_energy (M:=M) pe se b u sb hu S d v hl hd he hcnt
  apply hm.trans
  change 2*_ + L*_ ≤ _
  linarith only [sub,aux,mul_le_mul_of_nonneg_left
    (div_le_self (show 0 ≤ 10^12*e^2 by positivity) k1) pl]
