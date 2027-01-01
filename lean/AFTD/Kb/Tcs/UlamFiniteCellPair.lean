import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.Tcs.UlamCellSmoothing
import AFTD.Kb.Tcs.UlamCellPowerStep
import AFTD.Kb.Tcs.UlamCellJumpCharge

/-!
# ulam_finite_cell_pair

Topic: combinatorics   Node: a41290c4fd47

Provenance: helper lemma. IN-3898, OP-4544. Helper for ulam_uniform_order_pair, toward ulam_anticode_conjecture (arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6). See state/campaigns/ulam_anticode_conjecture/product.md. Compare the finite product conclusion of arXiv:math/0703683 Theorem 1.14 and Proposition 1.15, and the discrete induction of https://theoryofcomputing.org/articles/v012a004/ Section 2.

Given c>0, H≥1 and 0≤ρ<1 there are a natural degree d and positive thresholds τ and κ uniform in the finite product dimension and nonempty finite uniform coordinate alphabet. Two unit interval functions with means at least c respect two families of coordinate relations. At each coordinate each class of allowed single-variable functions has every squared value at most H times the mean square and the two classes have maximal correlation at most ρ. If at each coordinate the smaller of the two influences through degree d is at most τ, the mean product is at least κ. Influence sums the squared orthogonal components of degree at most d involving that coordinate.
-/

set_option maxHeartbeats 1800000
namespace UPulse
open UFans Finset
open scoped BigOperators
noncomputable section
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

variable {L R : ι → A → A → Prop} {H ρ s : ℝ} {f g : (ι → A) → ℝ}

lemma budget_nonneg (r : ℕ) {a : ℝ} (ap : 0 < a) (f : (ι → A) → ℝ) (S : Finset ι) :
    0 ≤ budget r a f S := by
  have h (g : (ι → A) → ℝ) : 0 ≤ varpart g S := expect_nonneg fun _ _ => sq_nonneg _
  exact add_nonneg (mul_nonneg (by positivity) (h _)) (mul_nonneg (by norm_num) (h _))

lemma pin_all (f : (ι → A) → ℝ) (x : ι → A) : pin univ f x = f x := by
  rw [← parts, powerset_univ, UFans.split]

lemma pin_none (f : (ι → A) → ℝ) (x : ι → A) : pin ∅ f x = 𝔼 y, f y := by
  have e (y : ι → A) : mix ∅ x y = y := by ext; simp [mix]
  simp only [pin,e]

lemma budget_bound (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (sp : 0 ≤ s) (sh : s ≤ 1)
    (r : ℕ) {a : ℝ} (ap : 0 < a) :
    budget r a (smooth s f) univ ≤ 17*a+4*(s^2)^(r+1) := by
  have h : (𝔼 x, (smooth s f x)^2) ≤ 1 :=
    expect_le univ_nonempty fun x _ => pow_le_one₀ (smooth_range sp sh hf x).1
      (smooth_range sp sh hf x).2
  simp only [budget,varpart,pin_all,tail]
  exact add_le_add (mul_le_of_le_one_right (by positivity) h)
    (mul_le_mul_of_nonneg_left (tail_le f r sp sh hf) (by norm_num))

lemma pulse_bound (gap : Gap L R ρ) (rp : 0 ≤ ρ) (rh : ρ < 1)
    (hh : 1 ≤ H) (atL : Atom L H) (atR : Atom R H)
    (lf : Live L f) (rg : Live R g) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (sp : 0 ≤ s) (sh : s ≤ 1)
    (k r d : ℕ) (kr : ((k:ℝ)+2)*ρ ≤ k+1) (a : ℝ) (ap : 0 < a) (ah : a ≤ 1)
    (small : ∀ i, min (infLow d f i) (infLow d g i) + (s^2)^(d+1) ≤ a^4 / (144*H)^r) :
    ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) ≤ (𝔼 x, f x * g x) +
      2*(1-s)/(1-ρ) + loss k * (34*a+8*(s^2)^(r+1)) := by
  let F := smooth s f
  let G := smooth s g
  have fb := smooth_range sp sh hf
  have gb := smooth_range sp sh hg
  have val (S : Finset ι) : pot k F G ∅ ≤
      pot k F G S + loss k * (budget r a F S + budget r a G S) := by
    induction S using Finset.induction_on with
    | empty =>
      exact le_add_of_nonneg_right (mul_nonneg (loss_pos k).le
        (add_nonneg (budget_nonneg _ ap _ _) (budget_nonneg _ ap _ _)))
    | @insert i S hi ih =>
      refine ih.trans (ulam_cell_jump_charge gap rp hh atL atR (lf.smooth s) (rg.smooth s)
        fb gb k r kr a ap ah hi ?_)
      refine le_trans ?_ (small i)
      rcases le_total (infLow d f i) (infLow d g i) with h|h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (jump_le f S i d sp sh hf)
      rw [min_eq_right h]
      exact (min_le_right _ _).trans (jump_le g S i d sp sh hg)
  have base : pot k F G ∅ = ((𝔼 x, f x)*(𝔼 x, g x))^(k+2) := by
    simp only [pot,F,G,pin_none,smooth_mean,Fintype.expect_const]
  have endp : pot k F G univ ≤ (𝔼 x, F x*G x) := by
    simp only [pot,pin_all]
    refine expect_le_expect fun x _ => ?_
    have b : 0 ≤ F x*G x := mul_nonneg (fb x).1 (gb x).1
    have u : F x * G x ≤ 1 := mul_le_one₀ (fb x).2 (gb x).1 (gb x).2
    simpa only [pow_one] using pow_le_pow_of_le_one b u (show 1 ≤ k+2 by omega)
  have price : budget r a F univ + budget r a G univ ≤ 34*a+8*(s^2)^(r+1) := by
    unfold F G
    linarith only [budget_bound hf sp sh r ap,budget_bound hg sp sh r ap]
  rw [← base]
  exact (val univ).trans (add_le_add (endp.trans (ulam_cell_smoothing gap rp rh lf rg hf hg sp sh))
    (mul_le_mul_of_nonneg_left price (loss_pos k).le))

end
end UPulse
open UFans Finset UPulse
open scoped BigOperators

theorem ulam_finite_cell_pair {c H ρ : ℝ} (hc : 0 < c) (hh : 1 ≤ H)
    (rp : 0 ≤ ρ) (rh : ρ < 1) :
    ∃ d : ℕ, ∃ τ κ : ℝ, 0 < τ ∧ 0 < κ ∧
      ∀ {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
        {L R : ι → A → A → Prop} {f g : (ι → A) → ℝ},
        Gap L R ρ → Atom L H → Atom R H → Live L f → Live R g →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        c ≤ (𝔼 x, f x) → c ≤ (𝔼 x, g x) →
        (∀ i, min (infLow d f i) (infLow d g i) ≤ τ) →
        κ ≤ (𝔼 x, f x * g x) := by
  have gp : 0 < 1 - ρ := sub_pos.mpr rh
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ρ))
  have kr : ((k : ℝ) + 2) * ρ ≤ k + 1 := by
    linarith only [(div_lt_iff₀ gp).mp hk, rh]
  let ε : ℝ := (c*c)^(k+2) / 4
  have ep : 0 < ε := by unfold ε; positivity
  have lp : 0 < loss k := by unfold loss; positivity
  obtain ⟨u, up, ub⟩ := exists_between
    (show (0 : ℝ) < min 1 (ε * (1 - ρ) / 2) by positivity)
  obtain ⟨u1, ue⟩ := lt_min_iff.mp ub
  let s := 1 - u
  have sp : 0 ≤ s := sub_nonneg.mpr u1.le
  have sh : s < 1 := sub_lt_self 1 up
  have shift : 2 * (1 - s) / (1 - ρ) ≤ ε := by
    apply (div_le_iff₀ gp).mpr
    unfold s
    linarith only [ue]
  obtain ⟨a, ap, ab⟩ := exists_between
    (show (0 : ℝ) < min 1 (ε / (42 * loss k)) by positivity)
  obtain ⟨a1, ae⟩ := lt_min_iff.mp ab
  have sqs : s^2 < 1 := by
    rw [sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_left sp sh.le) sh
  have tiny (v : ℝ) (vp : 0 < v) : ∃ n : ℕ, (s^2)^(n+1) ≤ v := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one vp sqs
    refine ⟨n, ?_⟩
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (sq_nonneg s) n) sqs.le).trans hn.le
  obtain ⟨r, hr⟩ := tiny a ap
  have remainder : loss k * (34*a + 8*(s^2)^(r+1)) ≤ ε := by
    have h := (lt_div_iff₀ (show 0 < 42 * loss k by positivity)).mp ae
    linarith only [h, mul_le_mul_of_nonneg_left hr lp.le]
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one hh
  let τ := a^4 / (144 * H)^r / 2
  have tp : 0 < τ := by unfold τ; positivity
  obtain ⟨d, hd⟩ := tiny τ tp
  refine ⟨d, τ, ε, tp, ep, ?_⟩
  intro ι A fi di fa na L R f g gap atL atR lf rg hf hg cf cg hs
  have small (i : ι) :
      min (infLow d f i) (infLow d g i) + (s^2)^(d+1) ≤ a^4 / (144*H)^r := by
    have h := add_le_add (hs i) hd
    unfold τ at h
    linarith only [h]
  have est := pulse_bound gap rp rh hh atL atR lf rg hf hg sp sh.le
    k r d kr a ap a1.le small
  have base : 4 * ε ≤ ((𝔼 x, f x) * (𝔼 x, g x))^(k+2) := by
    have h := pow_le_pow_left₀ (mul_nonneg hc.le hc.le)
      (mul_le_mul cf cg hc.le (hc.le.trans cf)) (k+2)
    unfold ε
    linarith only [h]
  linarith only [base, est, shift, remainder, ep]
