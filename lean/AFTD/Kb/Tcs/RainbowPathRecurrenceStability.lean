import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPathDifferenceBound
import AFTD.Kb.Tcs.RainbowPathCenteredBudget
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rainbow_path_recurrence_stability

Topic: combinatorics   Node: 1104c8db9f27

Provenance: helper lemma. OP-4899, IN-4004. The palette question after Theorem A of arXiv:2612.51107, p. 2. Scalar part of the all-length palette threshold.

Take m≥2 and q at least 256m⁶(1+4m(m²+1))². Any nonincreasing sequence P with P_1=1 and P_2=1−1/q−D for nonnegative D and satisfying the quadratic difference bound of rainbow_path_difference_bound obeys P_m+D/2 ≤ (q)_m/q^m.
-/

set_option maxHeartbeats 1600000
set_option maxHeartbeats 900000
namespace RP
noncomputable section
def bench (q d : ℕ) : ℝ := (q.descFactorial d : ℝ)/(q:ℝ)^d
def gap (q : ℕ) (P : ℕ → ℝ) (d : ℕ) := P (d+1) - rate q d * P d
def cutoff (m : ℕ) : ℕ := 256*m^6*(1+4*m*(m^2+1))^2

variable {m q d : ℕ}

lemma rate_nn (hq : 0 < q) (hd : d ≤ q) : 0 ≤ rate q d :=
  sub_nonneg.mpr ((div_le_one (by positivity : 0 < (q:ℝ))).mpr (by exact_mod_cast hd))

lemma rate_le (q d : ℕ) : rate q d ≤ 1 :=
  sub_le_self _ (by positivity)

lemma bench_one (hq : 0 < q) : bench q 1 = 1 := by
  rw [bench, Nat.descFactorial_one, pow_one, div_self (by positivity : (q:ℝ) ≠ 0)]

lemma bench_succ (hq : 0 < q) (hd : d ≤ q) :
    bench q (d+1) = rate q d * bench q d := by
  unfold bench rate
  rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hd, pow_succ]
  field_simp

lemma bench_twice (hq : 0 < q) (hd : d ≤ q) : 2*(1 - bench q d) ≤ (d:ℝ)^2/q := by
  induction d with
  | zero => simp [bench]
  | succ d ih =>
    have prev := ih (by omega)
    have cap : bench q d ≤ 1 := by
      apply (div_le_one (by positivity : (0:ℝ) < (q:ℝ)^d)).mpr
      exact_mod_cast Nat.descFactorial_le_pow q d
    have loss : ((d:ℝ)/q)*bench q d ≤ (d:ℝ)/q := mul_le_of_le_one_right (by positivity) cap
    have ext : ((d:ℝ)^2/q) + 2*((d:ℝ)/q) ≤ ((d:ℝ)+1)^2/q := by
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α:=ℝ) d]) (by positivity)
    rw [bench_succ hq (by omega),rate,Nat.cast_succ]
    linarith only [prev,loss,ext]

lemma bench_low (hq : 0 < q) (hd : d ≤ q) : 1 - bench q d ≤ (d:ℝ)^2/q := by
  linarith only [bench_twice hq hd,show 0 ≤ (d:ℝ)^2/q by positivity]

lemma cutoff_large (hm : 2 ≤ m) : m < cutoff m ∧ 4*m^2 ≤ cutoff m := by
  have first : m < 4*m^2 := by nlinarith only [hm]
  have hm2 : m^2 ≤ m^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hdim := Nat.mul_le_mul_left (256*m^6) (show 1 ≤ (1+4*m*(m^2+1))^2 by
    have h : 0 < (1+4*m*(m^2+1))^2 := by positivity
    omega)
  unfold cutoff
  rw [mul_one] at hdim
  omega

lemma threshold_params (hm : 2 ≤ m) (hq : cutoff m ≤ q) :
    ∃ δ r : ℝ, 0 < δ ∧ 4*(m:ℝ)*δ = 1 ∧ 0 < r ∧ r ≤ 1 ∧
      r*(1+2*(m:ℝ)*coef m) = δ^2 ∧ (m:ℝ)^2/q ≤ r^2 ∧
      ∀ d ≤ m, 1 - δ ≤ rate q d := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbig := cutoff_large hm
  have hqpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let δ : ℝ := 1/(4*(m:ℝ))
  let v : ℝ := 1 + 2*(m:ℝ)*coef m
  let r := δ^2/v
  have hd : 0 < δ := by unfold δ; positivity
  have hd4 : 4*(m:ℝ)*δ = 1 := by unfold δ; field_simp
  have hd1 : δ ≤ 1 := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [h,hd,hd4]
  have hv : 1 ≤ v := le_add_of_nonneg_right (by unfold coef; positivity)
  have hp : 0 < v := lt_of_lt_of_le one_pos hv
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := (div_le_one hp).mpr ((pow_le_one₀ hd.le hd1).trans hv)
  refine ⟨δ, r, hd, hd4, hr, hr1, div_mul_cancel₀ _ hp.ne', ?_, ?_⟩
  · have c : (m:ℝ)^2 * (4*(m:ℝ))^4 * v^2 ≤ q := by
      calc
        _ = 256*(m:ℝ)^6*(1+4*(m:ℝ)*((m:ℝ)^2+1))^2 := by unfold v coef; ring
        _ ≤ _ := by unfold cutoff at hq; exact_mod_cast hq
    apply (div_le_iff₀ hqpos).mpr
    calc
      _ = r^2 * ((m:ℝ)^2 * (4*(m:ℝ))^4 * v^2) := by
        unfold r δ
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left c (sq_nonneg _)
  intro d hd'
  apply sub_le_sub_left
  apply (div_le_div_iff₀ hqpos (by positivity : 0 < 4*(m:ℝ))).mpr
  have c : d * (4*m) ≤ 1*q := by nlinarith only [Nat.mul_le_mul_right m hd', hbig.2.trans hq]
  exact_mod_cast c

lemma dual_diff {D x A δ : ℝ} (hd : 0 < δ) (hD : 0 ≤ D) (hA : A ≤ δ^2)
    (h : ∀ t : ℝ, 0 < t → 2*t*x ≤ D^2 + t^2*A) : x ≤ δ*D := by
  by_contra! high
  have nn : 0 ≤ δ*D := mul_nonneg hd.le hD
  have pos : 0 < x := nn.trans_lt high
  have u := (h (x/δ^2) (by positivity)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (sq_nonneg _)))
  field_simp at u
  linarith only [u, mul_pos (sub_pos.mpr high) (add_pos_of_pos_of_nonneg pos nn)]

lemma bracket {δ r x y : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrate : r*(1+2*(m:ℝ)*coef m) = δ^2) (hd : d ≤ m)
    (hx : x ≤ r^2) (hy : y ≤ r^2) :
    x + coef d * ((d:ℝ) * (r + y/r)) ≤ δ^2 := by
  have e : y/r ≤ r := (div_le_iff₀ hr).mpr (by rw [← sq]; exact hy)
  have c : coef d ≤ coef m := by unfold coef; gcongr
  have non : 0 ≤ coef d := by unfold coef; positivity
  calc
    _ ≤ r + coef d * ((d:ℝ) * (r+r)) := by
      exact add_le_add (hx.trans (by nlinarith only [hr,hr1]))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [e])
          (by positivity)) non)
    _ ≤ r + coef m * ((m:ℝ) * (r+r)) := by
      have cm : 0 ≤ coef m := non.trans c
      gcongr
    _ = _ := by rw [← hrate]; ring

lemma gap_succ (q d : ℕ) (P : ℕ → ℝ) :
    gap q P (d+1) = rate q (d+1) * gap q P d + diff q P d := by
  unfold gap diff
  ring

lemma compare_gaps_stable (hm : 2 ≤ m) (hq : m < q)
    (P : ℕ → ℝ) (D : ℝ) (p1 : P 1 = 1) (hD : 0 ≤ D) (p2 : P 2 = 1 - 1/(q:ℝ) - D)
    {δ : ℝ} (hd : 0 < δ) (hd4 : 4*(m:ℝ)*δ = 1)
    (hrate : ∀ d ≤ m, 1 - δ ≤ rate q d)
    (err : ∀ d : ℕ, 0 < d → d+1 < m → diff q P d ≤ δ * D) :
    P m + D/2 ≤ bench q m := by
  have pos : 0 < q := by omega
  have step (i : ℕ) : i+1 < m → gap q P (i+1) ≤ (2*(i:ℝ)*δ-1)*D := by
    induction i with
    | zero =>
      intro _
      change P 2 - rate q 1 * P 1 ≤ (2*((0:ℕ):ℝ)*δ-1)*D
      rw [p1,p2,rate,Nat.cast_one,Nat.cast_zero]
      exact le_of_eq (by ring)
    | succ i ih =>
      intro hi
      have u := mul_le_mul_of_nonneg_left (ih (by omega))
        (rate_nn pos (by omega : i+2 ≤ q))
      have v := mul_le_mul_of_nonneg_right (rate_le q (i+2))
        (show 0 ≤ 2*(i:ℝ)*δ by positivity)
      have w : rate q (i+2) * (2*(i:ℝ)*δ - 1) ≤ 2*(i:ℝ)*δ-1+δ := by
        linarith only [v, hrate (i+2) (by omega)]
      have z := mul_le_mul_of_nonneg_right w hD
      rw [gap_succ, Nat.cast_succ]
      linarith only [u,z, err (i+1) (by omega) hi]
  have follows (i : ℕ) (hi : i+1 < m) : P (i+2) + D/2 ≤ rate q (i+1) * P (i+1) := by
    have im : (i:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show i ≤ m by omega)
    have neg : 2*(i:ℝ)*δ - 1 ≤ -1/2 := by
      linarith only [hd4,mul_le_mul_of_nonneg_right im hd.le]
    have aux := (step i hi).trans (mul_le_mul_of_nonneg_right neg hD)
    unfold gap at aux
    linarith only [aux]
  have compare (k : ℕ) : k+1 ≤ m → P (k+1) ≤ bench q (k+1) := by
    induction k with
    | zero => intro _; rw [Nat.zero_add,p1,bench_one pos]
    | succ k ih =>
      intro hk
      rw [bench_succ pos (by omega : k+1 ≤ q)]
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ D/2)).trans ((follows k (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (rate_nn pos (by omega))))
  have eq : m-2+2 = m := by omega
  have last := (follows (m-2) (by omega)).trans
    (mul_le_mul_of_nonneg_left (compare (m-2) (by omega)) (rate_nn pos (by omega)))
  rw [← bench_succ pos (by omega : m-2+1 ≤ q)] at last
  rwa [eq] at last

lemma scalar_stable (m q : ℕ) (hm : 2 ≤ m) (hq : cutoff m ≤ q)
    (P : ℕ → ℝ) (D : ℝ) (p1 : P 1 = 1) (mono : Antitone P) (hD : 0 ≤ D)
    (p2 : P 2 = 1 - 1/(q:ℝ) - D)
    (h : ∀ d : ℕ, 0 < d → d+1 < q → ∀ t r : ℝ, 0 < t → 0 < r →
      2*t*diff q P d ≤ D^2 + t^2 * (1 - P d + coef d * ((d:ℝ) * (r + (1-P 2)/r)))) :
    P m + D/2 ≤ (q.descFactorial m : ℝ)/(q:ℝ)^m := by
  have mq : m < q := (cutoff_large hm).1.trans_le hq
  obtain ⟨δ,r,hd,hd4,hr,hr1,he,hsq,hrate⟩ := threshold_params hm hq
  rcases le_total (P m + D/2) (bench q m) with win|lower
  · exact win
  have small (d : ℕ) (hdm : d ≤ m) : 1 - P d ≤ r^2 := by
    have ff : 1 - P d ≤ 2*(1 - bench q m) := by
      linarith only [mono hm, mono hdm, p2, lower, show 0 ≤ 1/(q:ℝ) by positivity]
    exact ff.trans ((bench_twice (by omega) mq.le).trans hsq)
  apply compare_gaps_stable hm mq P D p1 hD p2 hd hd4 hrate
  intro d pos short
  apply dual_diff hd hD (bracket hr hr1 he (by omega : d ≤ m) (small d (by omega)) (small 2 hm))
  exact fun t ht => h d pos (by omega) t r ht hr

end
end RP

theorem rainbow_path_recurrence_stability {m q : ℕ} (hm : 2 ≤ m) (hq : RP.cutoff m ≤ q)
    (P : ℕ → ℝ) (D : ℝ) (p1 : P 1 = 1) (mono : Antitone P) (hD : 0 ≤ D)
    (p2 : P 2 = 1 - 1/(q:ℝ) - D)
    (h : ∀ d : ℕ, 0 < d → d+1 < q → ∀ t r : ℝ, 0 < t → 0 < r →
      2*t*RP.diff q P d ≤ D^2 + t^2 * (1 - P d + RP.coef d * ((d:ℝ) * (r + (1-P 2)/r)))) :
    P m + D/2 ≤ (q.descFactorial m : ℝ)/(q:ℝ)^m := by
  exact RP.scalar_stable m q hm hq P D p1 mono hD p2 h
