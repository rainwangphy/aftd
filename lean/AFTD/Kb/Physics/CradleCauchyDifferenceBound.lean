import AFTD.Prelude
import AFTD.Kb.Physics.CradleInverseSineResolvent
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# cradle_cauchy_difference_bound

Topic: classical_mechanics   Node: c498f74a3585

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Take fixed real points x separated by at least one and an ordered list y with consecutive gaps at most M≥1, also at distance at least one from x. The sum of squared successive differences of f(t)=∑ aⱼ/(xⱼ−t) on y, plus its squared final value, is at most 20 M times the sum of squared coefficients.
-/

namespace CradleResponse
open Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {d n : ℕ} {x : Fin d → ℝ} {y : Fin (n+1) → ℝ}

theorem decay (sep : ∀ i j, i ≠ j → 1 ≤ |x i-x j|)
    {z : ℝ} (far : ∀ j, 1 ≤ |x j-z|) :
    ∑ j, (1/(x j-z))^2 ≤ 4 := by
  let b := fun i => ⌊|x i-z|-1⌋₊
  have pair (i j) (h : b i=b j) : |x i-z| < |x j-z|+1 := by
    have t : |x i-z|-1 < (b i:ℝ)+1 := Nat.lt_floor_add_one _
    rw [h] at t
    have u : (b j:ℝ) ≤ |x j-z|-1 := Nat.floor_le (sub_nonneg.mpr (far j))
    linarith
  have piece (S : Finset (Fin d)) (inj : Set.InjOn b S) :
      ∑ i ∈ S, (1/(x i-z))^2 ≤ 2 := by
    have a := CradleLinear.unit_square (S.image b)
    rw [sum_image inj] at a
    refine le_trans (sum_le_sum fun i _ => ?_) a
    rw [←sq_abs,abs_div,abs_one]
    apply pow_le_pow_left₀ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by
      have t : (b i:ℝ) ≤ |x i-z|-1 := Nat.floor_le (sub_nonneg.mpr (far i))
      linarith)
  have l : ∑ i ∈ univ.filter (fun j => x j ≤ z), (1/(x i-z))^2 ≤ 2 := by
    apply piece
    intro i hi j hj h
    have a := pair i j h
    have c := pair j i h.symm
    rw [abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp hi).2),
      abs_of_nonpos (sub_nonpos.mpr (mem_filter.mp hj).2)] at a c
    by_contra ne
    exact (sep _ _ ne).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have r : ∑ i ∈ univ.filter (fun j => ¬ x j ≤ z), (1/(x i-z))^2 ≤ 2 := by
    apply piece
    intro i hi j hj h
    have a := pair i j h
    have c := pair j i h.symm
    rw [abs_of_pos (sub_pos.mpr (not_le.mp (mem_filter.mp hi).2)),
      abs_of_pos (sub_pos.mpr (not_le.mp (mem_filter.mp hj).2))] at a c
    by_contra ne
    exact (sep _ _ ne).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have t := add_le_add l r
  rw [sum_filter_add_sum_filter_not] at t
  exact t.trans (by norm_num)

def pole (x t : ℝ) := 1/(x-t)
def charge (x t : ℝ) := pole x t + if x<t then 4 else 0

theorem left_bounds {x t : ℝ} (f : 1 ≤ |x-t|) (p : t ≤ x) :
    0 ≤ pole x t ∧ pole x t ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr p)] at f
  unfold pole
  exact ⟨one_div_nonneg.mpr (sub_nonneg.mpr p),one_div_le_one_div_of_le one_pos f |>.trans (by norm_num)⟩

theorem right_bounds {x t : ℝ} (f : 1 ≤ |x-t|) (p : x < t) :
    -1 ≤ pole x t ∧ pole x t ≤ 0 := by
  have b := left_bounds (x:=t) (t:=x) (by rwa [abs_sub_comm]) p.le
  rw [show pole x t = -pole t x by rw [pole,pole,←neg_sub t,div_neg_eq_neg_div]]
  constructor <;> linarith

theorem charge_bounds {x t : ℝ} (f : 1 ≤ |x-t|) : 0 ≤ charge x t ∧ charge x t ≤ 4 := by
  unfold charge
  split_ifs with h
  · constructor <;> linarith [right_bounds f h]
  constructor <;> linarith [left_bounds f (not_lt.mp h)]

theorem change_bound {x t u : ℝ} (tu : t ≤ u) (ft : 1 ≤ |x-t|) (fu : 1 ≤ |x-u|) :
    |pole x t - pole x u| ≤ charge x u - charge x t := by
  unfold charge
  rcases lt_or_ge x t with h|h
  · have a := h.trans_le tu
    rw [if_pos h,if_pos a,abs_le]
    have b : pole x t ≤ pole x u := by
      have y := one_div_le_one_div_of_le (sub_pos.mpr h) (sub_le_sub tu le_rfl)
      unfold pole
      rw [←neg_sub t,←neg_sub u,div_neg_eq_neg_div,div_neg_eq_neg_div]
      linarith
    constructor <;> linarith
  rw [if_neg h.not_gt]
  rcases lt_or_ge x u with b|b
  · rw [if_pos b,abs_le]
    constructor <;> linarith [left_bounds ft h,right_bounds fu b]
  have a : pole x t ≤ pole x u := by
    rw [abs_of_nonneg (sub_nonneg.mpr b)] at fu
    exact one_div_le_one_div_of_le (by linarith : 0 < x-u) (sub_le_sub le_rfl tu)
  rw [if_neg b.not_gt,abs_le];constructor <;> linarith

def entry (x : ℝ) (y : Fin (n+1) → ℝ) (k : Fin n) := pole x (y k.castSucc)-pole x (y k.succ)

theorem row {x : ℝ} (far : ∀ i, 1 ≤ |x-y i|) (hy : Monotone y) :
    (∑ i : Fin n, |entry x y i|) ≤ 4 := by
  let r := fun i => charge x (y i)
  have a : ∑ i : Fin n, |entry x y i| ≤ ∑ i : Fin n, (r i.succ-r i.castSucc) :=
    sum_le_sum fun i _ => change_bound (hy Fin.castSucc_lt_succ.le) (far _) (far _)
  rw [sum_sub_distrib] at a
  have p : 0 ≤ r 0 := (charge_bounds (far _)).1
  have q : r (Fin.last n) ≤ 4 := (charge_bounds (far _)).2
  linarith only [a,p,q,Fin.sum_univ_succ r,Fin.sum_univ_castSucc r]

theorem col {M : ℝ} (sep : ∀ i j, i ≠ j → 1 ≤ |x i-x j|)
    (far : ∀ j i, 1 ≤ |x j-y i|) (hy : Monotone y)
    (pM : 1 ≤ M) (b : ∀ i : Fin n, y i.succ-y i.castSucc ≤ M) (i : Fin n) :
    ∑ j, |entry (x j) y i| ≤ 4*M := by
  have pm : 0 ≤ M := by linarith
  have a (j) : |entry (x j) y i| ≤ M/2*
      ((1/(x j-y i.castSucc))^2+(1/(x j-y i.succ))^2) := by
    have g1 : x j-y i.castSucc ≠ 0 := abs_pos.mp (by linarith [far j i.castSucc])
    have g2 : x j-y i.succ ≠ 0 := abs_pos.mp (by linarith [far j i.succ])
    have e : entry (x j) y i = -((y i.succ-y i.castSucc)*
        ((1/(x j-y i.castSucc))*(1/(x j-y i.succ)))) := by
      unfold entry pole;field_simp;ring
    rw [e,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hy Fin.castSucc_lt_succ.le))]
    refine (mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)).trans ?_
    generalize 1/(x j-y i.castSucc) = u
    generalize 1/(x j-y i.succ) = v
    rw [abs_mul]
    have h := mul_nonneg pm (sq_nonneg (|u|-|v|))
    rw [sub_sq,sq_abs,sq_abs] at h
    linarith only [h]
  refine (sum_le_sum (s:=univ) fun j _ => a j).trans ?_
  rw [←mul_sum,sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left (decay sep (fun j => far j i.castSucc)) pm,
    mul_le_mul_of_nonneg_left (decay sep (fun j => far j i.succ)) pm]

theorem test (a b : Fin d → ℝ) :
    (∑ j, a j*b j)^2 ≤ (∑ j, |b j|)*(∑ j, |b j| * a j^2) := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt |b j|)
    (fun j => Real.sqrt |b j| * |a j|)
  simp only [←mul_assoc,Real.mul_self_sqrt (abs_nonneg _),mul_pow,
    Real.sq_sqrt (abs_nonneg _),sq_abs] at c
  rw [←sq_abs]
  apply le_trans _ c
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
    (le_of_eq (sum_congr rfl fun j _ => by rw [abs_mul,mul_comm]))) 2
end
end CradleResponse

open Finset

theorem cradle_cauchy_difference_bound {d n : ℕ} {M : ℝ}
    (x : Fin d → ℝ) (y : Fin (n+1) → ℝ)
    (sep : ∀ i j, i ≠ j → 1 ≤ |x i-x j|) (far : ∀ j i, 1 ≤ |x j-y i|)
    (hy : Monotone y) (pM : 1 ≤ M)
    (b : ∀ i : Fin n, y i.succ-y i.castSucc ≤ M) (a : Fin d → ℝ) :
    let f := fun i => ∑ j, a j*(1/(x j-y i))
    (∑ i : Fin n, (f i.castSucc-f i.succ)^2) + f (Fin.last n)^2 ≤ 20*M*∑ j, a j^2 := by
  let f := fun i => ∑ j, a j*(1/(x j-y i))
  have m : 0 ≤ M := by linarith
  let A := ∑ j, a j^2
  have p : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have u : f (Fin.last n)^2 ≤ 4*A := by
    have c := sum_mul_sq_le_sq_mul_sq univ a (fun j => 1/(x j-y (Fin.last n)))
    exact c.trans ((mul_le_mul_of_nonneg_left (CradleResponse.decay sep (fun j => far j (Fin.last n))) p).trans (le_of_eq (mul_comm _ _)))
  let R := fun j => CradleResponse.entry (x j) y
  have v : (∑ i : Fin n, (f i.castSucc-f i.succ)^2) ≤ 16*M*A := by
    calc
      _ ≤ ∑ i : Fin n, 4*M*(∑ j, |R j i| * a j^2) := by
        refine sum_le_sum fun i _ => ?_
        have h : f i.castSucc-f i.succ = ∑ j, a j*R j i := by
          unfold f;rw [←sum_sub_distrib]
          exact sum_congr rfl fun j _ => by unfold R CradleResponse.entry CradleResponse.pole;ring
        rw [h]
        exact (CradleResponse.test a (fun j => R j i)).trans
          (mul_le_mul_of_nonneg_right (CradleResponse.col sep far hy pM b i)
            (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
      _ ≤ _ := by
        rw [←mul_sum,sum_comm]
        have k : ∑ j, ∑ i, |R j i| * a j^2 ≤ 4*A := by
          unfold A;rw [mul_sum];refine sum_le_sum fun j _ => ?_
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (CradleResponse.row (far j) hy) (sq_nonneg _)
        linarith only [mul_le_mul_of_nonneg_left k m]
  change (∑ i : Fin n, (f i.castSucc-f i.succ)^2) + f (Fin.last n)^2 ≤ 20*M*A
  linarith only [u,v,mul_le_mul_of_nonneg_right pM p]
