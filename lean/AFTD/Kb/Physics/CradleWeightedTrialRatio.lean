import AFTD.Prelude
import AFTD.Kb.Physics.CradlePolynomialTrialWindows
import AFTD.Kb.Physics.CradleRepairedWaveFit
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleReflectedWaveFit
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_weighted_trial_ratio

Topic: classical_mechanics   Node: 3d9d2ac7e9d4

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. For the two residuals off the accurate windows use the same coefficient deviations from the central unit vector. Weight the finite square inequality by their absolute values and sum the row estimates first. The fourth-root mass loss twice still leaves an inverse square root gain. Absorb the direct correction into the lower bound on the original norm.

Let K=2M+1, t≥1 with t⁴≤K, e≥0, A≥1 and 10¹⁴(Ae)²≤1. Use the two trial identities for R,T and coefficients of cradle_polynomial_trial_windows with fourth-power decay. For a nonnegative weighted squared norm on finitely many grid points suppose the original P has squared norm ≥1/A. On a core G assume the squared residual of R against signed T is ≤Ae²/t² and the squared direct correction ≤Ae². Off G assume the original signed residual against Q₀ has squared norm ≤Ae²/K and each carrier squared norm ≤A/K. Then the full squared residual is at most (10⁷Ae/t)² times the full squared norm of R.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 4200
namespace CradleWeightedTrial
open CradleFit CradleCard
variable {M n : ℕ}

lemma sumsq (H : Finset (Fin (n+1))) (w : Fin (n+1) → ℝ)
    (pw : ∀ j, 0 ≤ w j) (u : ℤ → ℝ) (Q : ℤ → Fin (n+1) → ℝ)
    {D : ℝ} (row : ∀ m ∈ J M, (∑ j ∈ H, w j*(Q m j)^2) ≤ D) :
    (∑ j ∈ H, w j*(∑ m ∈ J M, |u m| *|Q m j|)^2) ≤
      (∑ m ∈ J M, |u m|)^2*D := by
  let L := ∑ m ∈ J M, |u m|
  have pl : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have aux (j : Fin (n+1)) (_ : j ∈ H) :
      w j*(∑ m ∈ J M, |u m| *|Q m j|)^2 ≤ L*(∑ m ∈ J M, |u m| *(w j*(Q m j)^2)) := by
    have h : (∑ m ∈ J M, |u m| *|Q m j|)^2 ≤ L*(∑ m ∈ J M, |u m| *(Q m j)^2) := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun i _ => abs_nonneg _
      · exact fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      intro i _
      rw [mul_pow,sq_abs (Q i j),sq_abs (u i)]
      exact le_of_eq (by rw [←sq_abs (u i)];ring)
    apply (mul_le_mul_of_nonneg_left h (pw j)).trans
    rw [mul_left_comm,mul_sum]
    exact le_of_eq (congrArg (fun v => L*v) (sum_congr rfl fun i _ => by ring))
  apply (sum_le_sum aux).trans
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pl
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (row m hm) (abs_nonneg _)

lemma scale {M : ℕ} {A t e : ℝ} (pa : 1 ≤ A) (pt : 1 ≤ t) (ht : t^4 ≤ K M)
    (pe : 0 ≤ e) (u : ℤ → ℝ)
    (decay : ∀ m ∈ J M, (1+|(m:ℝ)|)^3*(u m)^4 ≤ (10000*e)^4) :
    (∑ m ∈ J M, |u m|)^2*(A/K M) ≤ 10^10*A*e^2/t^2 := by
  have pk := kp M
  have tp : 0 < t := by linarith
  have hm := CradleSample.mass (M:=M) (by positivity : 0 ≤ 10000*e) u decay
  have h := pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) hm 2
  rw [mul_pow,CradleSample.root,Real.sq_sqrt (by positivity)] at h
  have k : (M:ℝ)+1 ≤ K M := by unfold K;linarith
  have lk : t^2 ≤ Real.sqrt (K M) := by
    rw [Real.le_sqrt (by positivity) pk.le,←pow_mul]
    exact ht
  have b : Real.sqrt ((M:ℝ)+1)*t^2 ≤ K M :=
    (mul_le_mul (Real.sqrt_le_sqrt k) lk (sq_nonneg _) (Real.sqrt_nonneg _)).trans
      (Real.mul_self_sqrt pk.le).le
  rw [←mul_div_assoc,div_le_div_iff₀ pk (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ A*t^2 by positivity),
    mul_le_mul_of_nonneg_left b (show 0 ≤ A*e^2 by positivity),
    show 0 ≤ A*e^2*K M by positivity]

lemma ratio {A e t P R C E : ℝ} (pa : 1 ≤ A) (pt : 1 ≤ t)
    (sm : 10^14*(A*e)^2 ≤ 1) (p : 1/A ≤ P) (c : P ≤ 2*C+2*R)
    (sc : C ≤ A*e^2+10^10*A*e^2/t^2)
    (se : E ≤ A*e^2/t^2+2*(A*e^2/t^2)+2*(10^10*A*e^2/t^2)) :
    E ≤ (10^7*A*e/t)^2 * R := by
  have ap : 0 < A := by linarith
  have tp : 0 < t := by linarith
  have cc := sc.trans (add_le_add (le_refl _) (div_le_self (by positivity)
    (show 1 ≤ t^2 from one_le_pow₀ pt)))
  rw [div_le_iff₀ ap] at p
  have rr : 1 ≤ 4*A*R := by
    linarith only [sm,p,mul_le_mul_of_nonneg_left c ap.le,mul_le_mul_of_nonneg_left cc ap.le,
      sq_nonneg (A*e)]
  apply se.trans
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,←add_div,div_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_right rr (show 0 ≤ A*e^2 by positivity),
      show 0 ≤ A*e^2 by positivity]) (sq_nonneg _)

end CradleWeightedTrial

theorem cradle_weighted_trial_ratio {n M : ℕ} {e A t : ℝ}
    (pe : 0 ≤ e) (pa : 1 ≤ A) (pt : 1 ≤ t) (ht : t^4 ≤ 2*(M:ℝ)+1)
    (sm : 10^14*(A*e)^2 ≤ 1)
    (c : ℤ → ℝ) (r : ℤ → ℕ) (r0 : r 0=1)
    (P R T : Polynomial ℝ) (Q : ℤ → Polynomial ℝ)
    (x w : Fin (n+1) → ℝ) (pw : ∀ j, 0 ≤ w j) (G : Finset (Fin (n+1))) :
    let K := 2*(M:ℝ)+1
    let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let E := fun (f : Fin (n+1) → ℝ) (S : Finset (Fin (n+1))) => ∑ j ∈ S, w j*(f j)^2
    let B := fun j => P.eval (x j)-(-1:ℝ)^j.val*(Q 0).eval (x j)
    let D := fun j => R.eval (x j)-(-1:ℝ)^j.val*T.eval (x j)
    (∀ m ∈ J, (1+|(m:ℝ)|)^3*(c m - if m=0 then 1 else 0)^4 ≤ (10000*e)^4) →
    (∀ y : ℝ, R.eval y=P.eval y-∑ m ∈ J, (if r m=0 then c m else 0)*(Q m).eval y) →
    (∀ (y : ℝ) (l : ℕ), R.eval y-(-1:ℝ)^l*T.eval y =
        P.eval y-∑ m ∈ J, c m*((-1:ℝ)^(r m*l)*(Q m).eval y)) →
    1/A ≤ E (fun j => P.eval (x j)) Finset.univ →
    E D G ≤ A*e^2/t^2 → E (fun j => P.eval (x j)-R.eval (x j)) G ≤ A*e^2 →
    E B Gᶜ ≤ A*e^2/K → (∀ m ∈ J, E (fun j => (Q m).eval (x j)) Gᶜ ≤ A/K) →
    E D Finset.univ ≤ (10^7*A*e/t)^2 * E (fun j => R.eval (x j)) Finset.univ := by
  intro K J E B D decay left right norm gc gd tail rows
  let u := fun m => c m - if m=0 then 1 else 0
  let X := fun m j => (Q m).eval (x j)
  let Z := fun j => ∑ m ∈ J, |u m| *|X m j|
  let L := fun j => P.eval (x j)-R.eval (x j)
  have pk : 0 < K := by unfold K;positivity
  have tp : 0 < t := by linarith
  have sz : E Z Gᶜ ≤ 10^10*A*e^2/t^2 := by
    have h := CradleWeightedTrial.sumsq (M:=M) Gᶜ w pw u X rows
    exact h.trans (CradleWeightedTrial.scale pa pt ht pe u decay)
  have ld (j) : |L j| ≤ Z j := by
    unfold L Z
    rw [left,sub_sub_cancel]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun m _ => ?_
    by_cases he : r m=0
    · have ne : m ≠ 0 := by intro h;rw [h,r0] at he;contradiction
      simp [he,ne,u,X,abs_mul]
    simp only [he,if_false,zero_mul,abs_zero]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have db (j) : |D j-B j| ≤ Z j := by
    let F := fun m => (-1:ℝ)^(r m*j.val)*X m j
    have eq : D j-B j= -(∑ m ∈ J, u m*F m) := by
      have ctr : (∑ m ∈ J, (if m=0 then (1:ℝ) else 0)*F m) = F 0 := by
        simp [ite_mul,show (0:ℤ) ∈ J from CradleCard.zi M]
      simp only [u,sub_mul,sum_sub_distrib,ctr]
      unfold D B
      rw [right]
      simp only [F,X,r0,one_mul]
      ring
    rw [eq,abs_neg]
    apply (abs_sum_le_sum_abs _ _).trans
    exact le_of_eq (sum_congr rfl fun m _ => by simp [F,abs_mul,abs_pow])
  have plus (f g : Fin (n+1) → ℝ) (S : Finset (Fin (n+1))) :
      E f S ≤ 2*E g S+2*E (fun j => f j-g j) S := by
    unfold E
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (pw j) (sq_nonneg (f j-2*g j))]
  have dom (f : Fin (n+1) → ℝ) (s : ∀ j, |f j| ≤ Z j) : E f Gᶜ ≤ E Z Gᶜ := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pw j)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (s j) 2
  have pwr (f : Fin (n+1) → ℝ) : E f univ=E f G + E f Gᶜ :=
    (sum_add_sum_compl G (fun j => w j*(f j)^2)).symm
  have bt : E B Gᶜ ≤ A*e^2/t^2 := by
    have h : t^2 ≤ K := (pow_le_pow_right₀ pt (show 2 ≤ 4 by decide)).trans ht
    exact tail.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
  have p : E (fun j => P.eval (x j)) univ ≤ 2*E L univ+2*E (fun j => R.eval (x j)) univ := by
    rw [add_comm (2*E L univ)]
    exact plus _ (fun j => R.eval (x j)) _
  apply CradleWeightedTrial.ratio pa pt sm norm p
  · rw [pwr]
    exact add_le_add gd ((dom _ ld).trans sz)
  rw [pwr,add_assoc]
  exact add_le_add gc ((plus D B Gᶜ).trans (add_le_add (mul_le_mul_of_nonneg_left bt (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ((dom _ db).trans sz) (by norm_num : (0:ℝ) ≤ 2))))
