import AFTD.Prelude

/-!
# multislope_bidding_cubic_certificate

Topic: online_algorithms   Node: 632c2a1a4eec

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate also appears in https://research.luminaryoddities.org/LO-2026-0497/v/1. This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

For some C>0 and each n≥1 there are increasing nonnegative prices d, nonincreasing tails w and a potential A with d(0)=A(0)=w(n)=0, w(0)>0 and A(n)>0. Each edge i<j≤n has potential rise at most w(i)d(j). The terminal potential strictly exceeds (exp(1)−C/n^(2/3)) times the sum over i<n of w(i)(d(i+1)−d(i)). All monotonicity conditions are restricted to indices through n and the prices are strictly increasing.
-/

namespace SkiDual
open Finset Real
noncomputable section
set_option maxHeartbeats 1000000

/-- Exponential loss from moving the step away from one. -/
lemma step_loss (t : ℝ) (ht : 0 ≤ t) :
    (t - 1)^2 / 4 ≤ exp (t - 1) - t := by
  have he := Real.add_one_le_exp ((t - 1) / 2)
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ (t - 1) / 2 + 1) he 2
  rw [pow_two (exp _), ← exp_add, show (t - 1) / 2 + (t - 1) / 2 = t - 1 by ring] at hs
  linarith

lemma step_square (t : ℝ) (ht : 0 ≤ t) : t^2 ≤ 12 * exp (t - 1) := by
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2)
    (by linarith [Real.add_one_le_exp (t / 2)] : t / 2 ≤ exp (t / 2)) 2
  rw [pow_two (exp _), ← exp_add, show t / 2 + t / 2 = t by ring] at he
  have h := mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (t-1)).le
  rw [← exp_add, sub_add_cancel] at h
  linarith

lemma step_cube (t : ℝ) (ht : 0 ≤ t) : t^3 ≤ 81 * exp (t - 1) := by
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ t / 3)
    (by linarith [Real.add_one_le_exp (t / 3)] : t / 3 ≤ exp (t / 3)) 3
  rw [pow_succ (exp _), pow_two (exp _), ← exp_add, ← exp_add,
    show t / 3 + t / 3 + t / 3 = t by ring] at he
  have h := mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (t-1)).le
  rw [← exp_add, sub_add_cancel] at h
  linarith

lemma step_estimate (u a t : ℝ) (ha : a^2 ≤ 1) (ht : 0 ≤ t) :
    t*u^2 + t^2*u*a + 2*t^3 ≤ exp (t-1) * (u^2 + u*a + 200) := by
  have hg : u^2 / 2 ≤ u^2 + u*a + 1 := by linarith [sq_nonneg (u+a)]
  have h := mul_le_mul (step_loss t ht) hg (by positivity)
    (by linarith [step_loss t ht, sq_nonneg (t-1)])
  linarith only [h, sq_nonneg ((t-1)*u-4*t*a), mul_le_mul_of_nonneg_left ha (sq_nonneg t),
    step_square t ht, step_cube t ht, exp_pos (t-1), ht]

/-- A quadratic arch of slope at most one, with inverse width r. -/
def arch (r s : ℝ) := s * (1 - r*s)
def slope (r s : ℝ) := 1 - 2*r*s

/-- Primitive of the squared arch. -/
def area (r s : ℝ) := s^3/3 - r*s^4/2 + r^2*s^5/5

/-- First-order correction to make the local estimates telescope. -/
def potential (r s : ℝ) := area r s + (arch r s)^2/2

def budget (r s : ℝ) := (arch r s)^2 + arch r s * slope r s + 200

lemma arch_bounds {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r*s ≤ 1) :
    0 ≤ arch r s ∧ arch r s ≤ s ∧ (slope r s)^2 ≤ 1 := by
  unfold arch slope
  have hp := mul_nonneg hr hs
  exact ⟨mul_nonneg hs (sub_nonneg.mpr hrs), mul_le_of_le_one_right hs (by linarith),
    by nlinarith [mul_nonneg hp (sub_nonneg.mpr hrs)]⟩

lemma area_mono {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hst : s ≤ t) (hrt : r*t ≤ 1) :
    area r s ≤ area r t := by
  have hp := (arch_bounds hr hs ((mul_le_mul_of_nonneg_left hst hr).trans hrt)).1
  have hq := (arch_bounds hr (hs.trans hst) hrt).1
  have hd := sub_nonneg.mpr hst
  rw [← sub_nonneg, show area r t - area r s =
    (t-s) * (((arch r s)^2 + arch r s * arch r t + (arch r t)^2)/3 +
      (arch r s + arch r t) * (t-s)^2*r/6 + (t-s)^4*r^2/30) by
        unfold area arch
        ring]
  positivity

lemma remainder_bounds (a b c : ℝ) (ha : a^2 ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    -2 ≤ (a^2 - 2*b)/3 - c*a/2 + c^2/5 ∧ (a^2 - 2*b)/3 - c*a/2 + c^2/5 ≤ 2 := by
  have hcc : c^2 ≤ 1 := by nlinarith
  constructor <;> linarith [sq_nonneg (a+c), sq_nonneg (a-c), sq_nonneg c, sq_nonneg a]

lemma area_step {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : r*(s+t) ≤ 1) :
    -2*t^3 ≤ area r (s+t) - area r s - t*(arch r s)^2 - t^2*arch r s*slope r s ∧
    area r (s+t) - area r s - t*(arch r s)^2 - t^2*arch r s*slope r s ≤ 2*t^3 := by
  have hrs : r*s ≤ 1 := by linarith [mul_nonneg hr ht]
  obtain ⟨hp,hu,ha⟩ := arch_bounds hr hs hrs
  have hb := (mul_le_mul_of_nonneg_left hu hr).trans hrs
  obtain ⟨hl,hh⟩ := remainder_bounds _ _ _ ha (mul_nonneg hr hp) hb (mul_nonneg hr ht)
    (by linarith [mul_nonneg hr hs])
  rw [show area r (s+t) - area r s - t*(arch r s)^2 - t^2*arch r s*slope r s =
    ((slope r s ^ 2 - 2*(r*arch r s))/3 - (r*t)*slope r s/2 + (r*t)^2/5)*t^3 by
      unfold area arch slope
      ring]
  exact ⟨mul_le_mul_of_nonneg_right hl (by positivity), mul_le_mul_of_nonneg_right hh (by positivity)⟩

lemma area_discount {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : r*(s+t) ≤ 1) :
    exp 1 * ((area r (s+t) - area r s)/exp (s+t)) * exp s ≤ budget r s := by
  have hrs : r*s ≤ 1 := by linarith [mul_nonneg hr ht]
  have ha := (arch_bounds hr hs hrs).2.2
  calc
    _ = (area r (s+t) - area r s)/exp (t-1) := by
      rw [exp_add, exp_sub]
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (exp_pos _), mul_comm]
      unfold budget
      linarith only [(area_step hr hs ht he).2, step_estimate (arch r s) (slope r s) t ha ht]


lemma budget_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r*s ≤ 1) : 0 ≤ budget r s := by
  unfold budget
  linarith only [(arch_bounds hr hs hrs).2.2, sq_nonneg (arch r s + slope r s),
    sq_nonneg (arch r s)]

lemma mesh_arch {r s h : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hrs : r*s ≤ 1) (hh : h = r^2) :
    h * arch r s ≤ 1 ∧ h * budget r s ≤ 202 := by
  obtain ⟨hp,hu,ha⟩ := arch_bounds hr hs hrs
  have hg := (mul_le_mul_of_nonneg_left hu hr).trans hrs
  have hhg : h * arch r s ≤ 1 := by
    rw [hh, pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hg hr).trans (by simpa using hr')
  have hhg' : h * (arch r s)^2 ≤ 1 := by
    rw [hh, ← mul_pow]
    simpa using pow_le_pow_left₀ (mul_nonneg hr hp) hg 2
  have hh' : h ≤ 1 := by rw [hh]; nlinarith
  have hga := mul_le_mul_of_nonneg_left (show slope r s ≤ 1 by nlinarith)
    (mul_nonneg (show 0 ≤ h by rw [hh]; positivity) hp)
  refine ⟨hhg, ?_⟩
  unfold budget
  linarith only [hhg,hhg',hh',hga]

lemma potential_step {r s h : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (he : r*(s+h) ≤ 1) (hh : h = r^2) :
    h * budget r s ≤ potential r (s+h) - potential r s + 204*h := by
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hh1 : h ≤ 1 := by rw [hh]; nlinarith
  have hrs : r*s ≤ 1 := by linarith [mul_nonneg hr hh0]
  have hb := (mul_le_mul_of_nonneg_left (arch_bounds hr hs hrs).2.1 hr).trans hrs
  have hga := (mesh_arch hr hr' hs hrs hh).1
  have hg : -1 ≤ h * arch r s * slope r s := by
    have hsl : -1 ≤ slope r s := by unfold slope; linarith
    linarith only [hga,mul_le_mul_of_nonneg_left hsl
      (mul_nonneg hh0 (arch_bounds hr hs hrs).1)]
  have hdiff : 0 ≤ (arch r (s+h))^2 - (arch r s)^2 - 2*h*arch r s*slope r s +
      2*h^2*r*arch r s := by
    refine le_of_le_of_eq (sq_nonneg (h*(slope r s-r*h))) ?_
    unfold arch slope
    ring
  unfold budget potential
  linarith only [(area_step hr hs hh0 he).1, hdiff, mul_le_mul_of_nonneg_left hg hh0,
    mul_le_mul_of_nonneg_left hb (sq_nonneg h), mul_le_mul_of_nonneg_left hh1 (sq_nonneg h),
    mul_le_mul_of_nonneg_left hh1 hh0]

lemma mesh_exp (h : ℝ) (hh : 0 ≤ h) (hh' : h ≤ 1) : exp h - 1 ≤ h + 3*h^2 := by
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-h)) (exp_pos h).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hp
  have he := (Real.exp_le_exp.mpr hh').trans exp_one_lt_three.le
  have hb : exp h ≤ 1+3*h := by linarith only [hp,mul_le_mul_of_nonneg_right he hh]
  linarith only [hp,mul_le_mul_of_nonneg_right hb hh]

lemma mesh_step {r s h : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (he : r*(s+h) ≤ 1) (hh : h = r^2) :
    (exp h - 1) * budget r s ≤ potential r (s+h) - potential r s + 1000*h := by
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hh1 : h ≤ 1 := by rw [hh]; nlinarith
  have hrs : r*s ≤ 1 := by linarith [mul_nonneg hr hh0]
  have hc := mul_le_mul_of_nonneg_right (mesh_exp h hh0 hh1) (budget_nonneg hr hs hrs)
  linarith only [hc, hh0, potential_step hr hr' hs he hh,
    mul_le_mul_of_nonneg_left (mesh_arch hr hr' hs hrs hh).2 hh0]


/-- The price of a noninitial grid point. -/
def price (x : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else exp (x i)

/-- Smallest edge weights satisfying all forward inequalities. -/
def weight (n : ℕ) (r : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  (range (n+1)).sup' (by simp)
    (fun j => (area r (x j) - area r (x i)) / exp (x j))

lemma price_strict {x : ℕ → ℝ} (hx : StrictMono x) : StrictMono (price x) := by
  intro i j hij
  unfold price
  rw [if_neg (show j ≠ 0 by omega)]
  split
  · exact exp_pos _
  exact exp_lt_exp.mpr (hx hij)

lemma weight_le {n : ℕ} {r : ℝ} {x : ℕ → ℝ} {i j : ℕ}
    (hj : j ≤ n) :
    (area r (x j) - area r (x i)) / exp (x j) ≤ weight n r x i := by
  exact Finset.le_sup' (fun k => (area r (x k) - area r (x i)) / exp (x k))
    (show j ∈ range (n+1) by simp [hj])

lemma weight_antitone {n : ℕ} {r : ℝ} {x : ℕ → ℝ} (hr : 0 ≤ r)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hrx : r * x n = 1)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    weight n r x j ≤ weight n r x i := by
  have hs : 0 ≤ x i := hx0 ▸ hx.monotone (Nat.zero_le i)
  have he := (mul_le_mul_of_nonneg_left (hx.monotone hj) hr).trans hrx.le
  have ha := area_mono hr hs (hx.monotone hij) he
  apply Finset.sup'_le
  intro k hk
  exact (div_le_div_of_nonneg_right (sub_le_sub_left ha _) (exp_pos _).le).trans
    (weight_le (i := i) (Nat.le_of_lt_succ (mem_range.mp hk)))

lemma weight_last {n : ℕ} {r : ℝ} {x : ℕ → ℝ} (hr : 0 ≤ r)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hrx : r * x n = 1) :
    weight n r x n = 0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    have hs : 0 ≤ x k := hx0 ▸ hx.monotone (Nat.zero_le k)
    have ha := area_mono hr hs (hx.monotone (Nat.le_of_lt_succ (mem_range.mp hk))) hrx.le
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (exp_pos _).le
  simpa using weight_le (r := r) (x := x) (i := n) (le_refl n)

lemma weight_bound {n : ℕ} {r : ℝ} {x : ℕ → ℝ} (hr : 0 ≤ r)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hrx : r * x n = 1)
    {i : ℕ} (hi : i ≤ n) :
    exp 1 * weight n r x i * exp (x i) ≤ budget r (x i) := by
  have hs : 0 ≤ x i := hx0 ▸ hx.monotone (Nat.zero_le i)
  have he := (mul_le_mul_of_nonneg_left (hx.monotone hi) hr).trans hrx.le
  unfold weight
  obtain ⟨j,hj,heq⟩ := (range (n+1)).exists_mem_eq_sup' (by simp)
    (fun k => (area r (x k) - area r (x i))/exp (x k))
  rw [heq]
  rcases le_total (x i) (x j) with hij|hji
  · have ht := (mul_le_mul_of_nonneg_left
      (hx.monotone (Nat.le_of_lt_succ (mem_range.mp hj))) hr).trans hrx.le
    have hed : x i + (x j - x i) = x j := by ring
    simpa only [hed] using area_discount hr hs (sub_nonneg.mpr hij)
      (show r*(x i + (x j - x i)) ≤ 1 by rwa [hed])
  have hj0 : 0 ≤ x j := hx0 ▸ hx.monotone (Nat.zero_le j)
  have ha := area_mono hr hj0 hji he
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (exp_pos _).le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (exp_pos _).le))
    (exp_pos _).le).trans (budget_nonneg hr hs he)


lemma mesh_weight {n : ℕ} {r h : ℝ} {x : ℕ → ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : StrictMono x) (hx0 : x 0 = 0) (hrx : r * x n = 1)
    (hstep : ∀ i, x (i+1) = x i + h) (hh : h = r^2)
    {i : ℕ} (hi : i < n) :
    exp 1 * (weight n r x i * (price x (i+1) - price x i)) ≤
      potential r (x (i+1)) - potential r (x i) + 1000*h + (if i = 0 then 200 else 0) := by
  have hs : 0 ≤ x i := hx0 ▸ hx.monotone (Nat.zero_le i)
  have he : r * (x i + h) ≤ 1 := by
    rw [← hstep]
    exact (mul_le_mul_of_nonneg_left (hx.monotone hi) hr).trans hrx.le
  have hnon : 0 ≤ exp h - 1 := sub_nonneg.mpr (Real.one_le_exp (by rw [hh]; positivity))
  have hbound := weight_bound hr hx hx0 hrx hi.le
  have hsub := (mul_le_mul_of_nonneg_left hbound hnon).trans (mesh_step hr hr' hs he hh)
  have hfirst : (if i = 0 then exp 1 * weight n r x i else 0) ≤
      (if i = 0 then 200 else 0) := by
    split
    · subst i
      simpa [hx0, budget, arch] using hbound
    exact le_rfl
  rw [hstep]
  refine le_trans (le_of_eq ?_) (add_le_add hsub hfirst)
  unfold price
  rw [if_neg (Nat.succ_ne_zero i), hstep, exp_add]
  split
  · rename_i hi0
    rw [hi0, hx0, exp_zero]
    ring
  ring

lemma total_weight {n : ℕ} {r h : ℝ} {x : ℕ → ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hn : 1 ≤ n) (hx : StrictMono x) (hx0 : x 0 = 0) (hrx : r * x n = 1)
    (hstep : ∀ i, x (i+1) = x i + h) (hh : h = r^2) :
    exp 1 * (∑ i ∈ range n, weight n r x i * (price x (i+1) - price x i)) ≤
      area r (x n) + 1000*n*h + 200 := by
  have he := Finset.sum_le_sum (s := range n) fun i hi =>
    mesh_weight hr hr' hx hx0 hrx hstep hh (mem_range.mp hi)
  rw [mul_sum]
  refine he.trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, Finset.sum_range_sub (fun i => potential r (x i))]
  have hn0 : 0 < n := hn
  simp [hx0, potential, area, arch, hrx, hn0]
  ring

lemma ratio {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D)
    (he : exp 1 * D ≤ L^3 / 30 + 1000*L + 200) :
    (exp 1 - 120000 / L^2) * D < L^3/30 := by
  have hp : 0 < L := by linarith
  by_contra! hc
  have hcost : 0 ≤ 120000 / L^2 * D := by positivity
  have hmin : L^3 / 30 ≤ 3*D := by
    linarith only [hc, hcost, mul_le_mul_of_nonneg_right exp_one_lt_three.le hD]
  have hmax : 120000 * D ≤ (1000*L+200)*L^2 := by
    rw [← div_le_iff₀ (by positivity : 0 < L^2), mul_div_right_comm]
    linarith only [hc, he]
  linarith only [hmin, hmax, mul_le_mul_of_nonneg_right hL (sq_nonneg L),
    (by positivity : 0 < L^3)]

lemma root_grid {n : ℕ} (hn : 1 ≤ n) : ∃ L : ℝ, 1 ≤ L ∧ L^3 = (n:ℝ) ∧
    L^2 = (n:ℝ) ^ ((2:ℝ)/3) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  refine ⟨(n:ℝ) ^ ((1:ℝ)/3), Real.one_le_rpow hn' (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
  norm_num

theorem certificate : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ d w A : ℕ → ℝ,
    d 0 = 0 ∧ (∀ i j, i < j → j ≤ n → d i < d j) ∧ w n = 0 ∧
    (∀ i j, i ≤ j → j ≤ n → w j ≤ w i) ∧ 0 < w 0 ∧ A 0 = 0 ∧
    (∀ i j, i < j → j ≤ n → A j - A i ≤ w i * d j) ∧ 0 < A n ∧
    (Real.exp 1 - C / (n : ℝ) ^ ((2 : ℝ)/3)) *
      (∑ i ∈ Finset.range n, w i * (d (i+1) - d i)) < A n := by
  refine ⟨120000, by norm_num, ?_⟩
  intro n hn
  obtain ⟨L,hL,hcube,hsq⟩ := root_grid hn
  have hp : 0 < L := by linarith
  let r := 1/L
  let h := r^2
  let x := fun i : ℕ => (i:ℝ)*h
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; exact div_le_self (by norm_num) hL
  have hh : 0 < h := by unfold h; positivity
  have hx : StrictMono x := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i:ℝ) < (j:ℝ)) hh
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = L := by
    unfold x h r
    rw [← hcube]
    field_simp
  have hrx : r * x n = 1 := by rw [hxn]; unfold r; field_simp
  have hstep : ∀ i, x (i+1) = x i + h := by intro i; simp [x, add_mul]
  have hz : area r (x 0) = 0 := by simp [hx0, area]
  have hz' : area r (x n) = L^3/30 := by
    rw [hxn]
    unfold area r
    field_simp
    <;> ring
  have hpos : 0 < area r (x n) := by rw [hz']; positivity
  have hlast := weight_last hr.le hx hx0 hrx
  have hanti := weight_antitone hr.le hx hx0 hrx
  refine ⟨price x, weight n r x, fun i => area r (x i), by simp [price],
    fun _ _ hij _ => price_strict hx hij, hlast, hanti, ?_, hz, ?_, hpos, ?_⟩
  · exact lt_of_lt_of_le (div_pos (sub_pos.mpr (hz.trans_lt hpos)) (exp_pos _))
      (weight_le (le_refl n))
  · intro i j hij hj
    rw [price, if_neg (show j ≠ 0 by omega)]
    exact (div_le_iff₀ (exp_pos _)).mp (weight_le hj)
  have hsum := total_weight hr.le hr' hn hx hx0 hrx hstep (rfl : h = r^2)
  have hnh : (n:ℝ)*h = L := hxn
  rw [hz', mul_assoc (1000:ℝ), hnh] at hsum
  simp only [← hsq, hz']
  refine ratio hL ?_ hsum
  refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ?_
  · exact hlast.ge.trans (hanti i n (mem_range.mp hi).le le_rfl)
  exact sub_nonneg.mpr ((price_strict hx) (Nat.lt_succ_self i)).le

end
end SkiDual

theorem multislope_bidding_cubic_certificate : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ d w A : ℕ → ℝ,
    d 0 = 0 ∧ (∀ i j, i < j → j ≤ n → d i < d j) ∧ w n = 0 ∧
    (∀ i j, i ≤ j → j ≤ n → w j ≤ w i) ∧ 0 < w 0 ∧ A 0 = 0 ∧
    (∀ i j, i < j → j ≤ n → A j - A i ≤ w i * d j) ∧ 0 < A n ∧
    (Real.exp 1 - C / (n : ℝ) ^ ((2 : ℝ)/3)) *
      (∑ i ∈ Finset.range n, w i * (d (i+1) - d i)) < A n := by
  exact SkiDual.certificate
