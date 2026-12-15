import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingAlignedBlock
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.GameTheoryEconomics.Game
import AFTD.Kb.Tcs.F

/-!
# ski_bidding_block_cost

Topic: online_algorithms   Node: 61c23ff2b19d

Provenance: helper lemma. OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. A step in the aligned construction for the sharp deficit.

For rates W and center X satisfying the local strict inequalities, a path reaching X at m can be extended by k transitions to X + (Rδ−10)F(X). The cost k times t cubed is at most C times the increase of the scaled arctangent primitive.
-/

namespace SkiWin.Game
open Real Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
variable (G : SkiWin.Game)

def J (x : ℝ) := (arctan x + x/(1+x^2))/2

lemma dJ (x : ℝ) : HasDerivAt J (1/(1+x^2)^2) x := by
  have y : 1+x^2 ≠ 0 := by positivity
  refine HasDerivAt.congr_deriv (((hasDerivAt_arctan x).add ((hasDerivAt_id' x).div
    (((hasDerivAt_id' x).pow 2).const_add (1:ℝ)) y)).div_const 2) ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma Jmono : Monotone J := by
  apply monotone_of_deriv_nonneg (fun x => (dJ x).differentiableAt)
  intro x;rw [(dJ x).deriv];positivity

lemma Jbound (a b : ℝ) : J b - J a ≤ π/2 := by
  by_contra! h
  obtain ⟨ε, he, he'⟩ := exists_between (sub_pos.mpr h)
  apply (not_le_of_gt (show π/2+ε < J b - J a by linarith))
  obtain ⟨u,h1,h2,h3⟩ := (eventually_ge_atTop b |>.and
    ((eventually_ge_atTop (-a)).and (eventually_gt_atTop (1/ε)))).exists
  have hu : 0 < u := lt_trans (by positivity) h3
  have sm : u/(1+u^2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [he,mul_le_mul_of_nonneg_left ((div_lt_iff₀ he).mp h3).le hu.le]
  refine (sub_le_sub (Jmono h1) (Jmono (by linarith : -u ≤ a))).trans ?_
  unfold J
  rw [arctan_neg, neg_sq,neg_div]
  linarith [arctan_lt_pi_div_two u]

def pot (x : ℝ) := J ((x-G.center)/G.t)
lemma diff (x : ℝ) : HasDerivAt G.pot (G.t^3/G.F x^2) x := by
  have pt := G.pos
  refine HasDerivAt.congr_deriv ((dJ _).comp x
    (((hasDerivAt_id' x).sub_const G.center).div_const G.t)) ?_
  unfold SkiWin.Game.F
  field_simp

lemma charge {X Y U C P : ℝ} {k : ℕ} (pos : 0 < P) (_pc : 0 < C)
    (step : Y = X+P*G.F X) (size : (k:ℝ)*G.F X * U^2 ≤ C*P)
    (bd : ∀ y, X ≤ y → y ≤ Y → G.F y ≤ U*G.F X) :
    (k:ℝ)*G.t^3 ≤ C*(G.pot Y-G.pot X) := by
  have f := G.fp X
  have xy : X < Y := by rw [step];linarith [mul_pos pos f]
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope G.pot (fun y => G.t^3/G.F y^2)
    xy (fun y _ => (G.diff y).continuousAt.continuousWithinAt) (fun y _ => G.diff y)
  have fy := G.fp y
  have gt := G.pos
  rw [eq_div_iff (by linarith : Y-X ≠ 0)] at h
  rw [← h,step, add_sub_cancel_left, div_mul_eq_mul_div₀, ← mul_div_assoc]
  rw [le_div_iff₀ (by positivity)]
  have e := pow_le_pow_left₀ fy.le (bd y hy.1.le hy.2.le) 2
  nlinarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (k:ℝ)*G.t^3),
    mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ G.F X*G.t^3)]

def err (K X : ℝ) := 2*K*|X-G.center| + K^2*G.F X
lemma variation {K X y : ℝ} (p : 0 ≤ K) (b : |y-X| ≤ K*G.F X) :
    (1-G.err K X)*G.F X ≤ G.F y ∧ G.F y ≤ (1+G.err K X)*G.F X := by
  have f := G.fp X
  have a : |G.F y-G.F X| ≤ G.err K X*G.F X := by
    rw [show G.F y-G.F X = (y-X)*(2*(X-G.center)+(y-X)) by unfold SkiWin.Game.F; ring,abs_mul]
    have e : |2*(X-G.center)+(y-X)| ≤ 2*|X-G.center|+K*G.F X := by
      refine (abs_add_le ..).trans (add_le_add ?_ b)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul b e (abs_nonneg _) (by positivity)).trans ?_
    unfold err;exact le_of_eq (by ring)
  obtain ⟨l,u⟩ := abs_le.mp a
  constructor <;> linarith

structure Rates (ski : Bool) (C : ℝ) where
  R : ℕ
  δ : ℝ
  γ : ℝ
  rr : 16 ≤ R
  dl : 1/8 < δ
  du : δ < 1/4
  gl : 0 < γ
  gu : γ < 1
  eq : SharpSki.β ski 0 * γ = δ
  speed : 0 < R*δ-10
  pc : 0 < C
  near : R*(log 2/γ) < C*(R*δ-10)

namespace Rates
variable {ski : Bool} {C : ℝ} (W : Rates ski C)
def P := W.R*W.δ-10
def K := (W.R:ℝ)+10
lemma kp : 0 < W.K := by unfold K;positivity
lemma pk : W.P ≤ W.K := by
  unfold P K
  nlinarith [W.du,Nat.cast_nonneg (α:=ℝ) W.R]
end Rates

variable {C : ℝ}
def cond (W : Rates G.ski C) (X : ℝ) : Prop :=
  let f := G.F X
  let a := X-10*f
  let b := X+W.P*f
  let E := G.err W.K X
  0 < a ∧ b+W.δ*f < G.r-1 ∧
  W.R*(W.δ*f)+W.δ*f < log (G.r-a) ∧ 1/4 < log (G.r-b) ∧
  (1+E)/100 < G.B*W.γ ∧
  (W.δ+G.B*W.γ)*(G.r-a) < 1-E-(|X-G.center|+W.K*f) ∧
  W.R*(log (G.r-a)/W.γ+f)*(1+E)^2 < C*W.P

end
end SkiWin.Game

set_option maxHeartbeats 2200000

open Real SkiWin.Game in
theorem ski_bidding_block_cost (G : SkiWin.Game) {C : ℝ} (W : Rates G.ski C) {m : ℕ} {X : ℝ} (P : G.Reach m X)
    (cnd : G.cond W X) :
    ∃ k : ℕ, G.Reach (m+k) (X+W.P*G.F X) ∧
      (k:ℝ)*G.t^3 ≤ C*(G.pot (X+W.P*G.F X)-G.pot X) := by
  let f := G.F X
  let a := X-10*f
  let b := X+W.P*f
  let D := W.δ*f
  let g := W.γ*f
  let E := G.err W.K X
  have pf : 0 < f := G.fp X
  have pd : 0 < D := mul_pos (by linarith [W.dl]) pf
  have pg : 0 < g := mul_pos W.gl pf
  change 0 < a ∧ b+D < G.r-1 ∧ W.R*D+D < log (G.r-a) ∧ 1/4 < log (G.r-b) ∧
    (1+E)/100 < G.B*W.γ ∧ (W.δ+G.B*W.γ)*(G.r-a) < 1-E-(|X-G.center|+W.K*f) ∧
    W.R*(log (G.r-a)/W.γ+f)*(1+E)^2 < C*W.P at cnd
  obtain ⟨pa,ub,len,rise,wall0,profit,budget⟩ := cnd
  have xa : a ≤ X := by unfold a;linarith
  have xb : X ≤ b := le_add_of_nonneg_right (mul_pos (show 0 < W.P from W.speed) pf).le
  have small (y : ℝ) (l : a ≤ y) (u : y ≤ b) : |y-X| ≤ W.K*G.F X := by
    have w : 10 ≤ W.K := by unfold Rates.K; simp
    change |y-X| ≤ W.K*f
    unfold a at l;unfold b at u
    rw [abs_le]
    constructor <;> nlinarith [W.pk]
  have plog : 0 < log (G.r-a) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.R) pd.le]
  let L := ⌈log (G.r-a)/g⌉₊
  have ll : log (G.r-a) ≤ (L:ℝ)*g := (div_le_iff₀ pg).mp (Nat.le_ceil _)
  have pl : 0 < L := Nat.ceil_pos.mpr (div_pos plog pg)
  have ul : (L:ℝ)*f ≤ log (G.r-a)/W.γ+f := by
    refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (div_pos plog pg).le).le pf.le).trans ?_
    unfold g
    have := W.gl
    field_simp
    exact le_of_eq (by ring)
  refine ⟨W.R*L,?_,G.charge (U:=1+E) W.speed W.pc rfl ?_ ?_⟩
  · refine ski_bidding_aligned_block G (a:=a) (b:=b) (D:=D) (g:=g) P pl W.rr pd pg pa.le
      (by linarith) ?_ ?_ ub.le len.le ll rise.le ?_ ?_
    · unfold a D g
      nlinarith [W.du,W.gu]
    · unfold a b D Rates.P;ring
    · unfold SkiWin.Game.wall
      have h := (G.variation W.kp.le (small b (xa.trans xb) le_rfl)).2
      change G.F b ≤ (1+E)*f at h
      unfold g
      nlinarith only [h,mul_le_mul_of_nonneg_right wall0.le pf.le]
    · intro y l u
      have sy := small y l u
      have h := (G.variation W.kp.le sy).1
      change (1-E)*f ≤ G.F y at h
      have uu : -( |X-G.center|+W.K*f) ≤ y-G.center := by
        linarith only [(abs_le.mp sy).1,neg_le_abs (X-G.center)]
      have ft : G.t^2 ≤ f := by unfold f SkiWin.Game.F;linarith [sq_nonneg (X-G.center)]
      have paid : (D+G.B*g)*(G.r-y) ≤ (G.V y-y)*(G.r-y) := by
        rw [G.gain y (by linarith)]
        calc
          _ ≤ (D+G.B*g)*(G.r-a) :=
            mul_le_mul_of_nonneg_left (by linarith) (by have := G.bp;positivity)
          _ = ((W.δ+G.B*W.γ)*(G.r-a))*f := by unfold D g;ring
          _ ≤ _ := by
            have := W.kp
            nlinarith only [h,mul_le_mul_of_nonneg_right profit.le pf.le,
              mul_le_mul_of_nonneg_right uu (sq_nonneg G.t),
              mul_le_mul_of_nonneg_left ft (by positivity : 0 ≤ |X-G.center|+W.K*f)]
      linarith only [le_of_mul_le_mul_right paid (show 0 < G.r-y by linarith)]
  · rw [Nat.cast_mul,mul_assoc (W.R:ℝ) (L:ℝ)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ul
      (Nat.cast_nonneg _)) (sq_nonneg _)).trans budget.le
  · intro y l u;exact (G.variation W.kp.le (small y (xa.trans l) u)).2
