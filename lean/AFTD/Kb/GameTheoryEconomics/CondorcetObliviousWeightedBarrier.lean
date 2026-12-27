import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousApproxRecurrence
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRobustLags
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousRunDecay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_oblivious_weighted_barrier

Topic: social_choice   Node: 2cc070d3ec0b

Provenance: original. Related work: IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

For each natural N and real t≥0 with 4t³=1 there exist a finite set s of natural numbers, nonnegative real weights w on all natural numbers summing to one over s and a real η>0 with the following property. On any finite probability space with masses d take four inputs Xᵢ and a reply Y with values in C, a bin map b:C→ℕ bounded by N, a natural threshold k and sequences p_n,q_n:C→[0,1]. Let H(x) be the indicator b(x)≥k, and Uᵢ the indicator that input i has bin strictly above each other input bin. Suppose X₀ and Y have the same law, E H(Y)=1−t, and the probability that all four input bins are below k is at most t⁴. For each i and all real f on C assume E(Uᵢ f(Y))=E(U₀ f(Y)). For i≠0 and nonnegative f assume E([b(Xᵢ)=b(X₀)] f(X₀))≤E f(X₀)/30000000000000. Suppose p₀=q₀=H and for all n and real f on C we have E(p_(n+1)(Y)f(Y))=E(p_n(X₀)H(Y)f(Y)) and E(f(X₀)q_(n+1)(X₀))=E(f(X₀)q_n(Y)). For every f:C→[0,1] and z in [0,1] suppose there is a in [0,1] such that for every g:C→[−1,1], E((1−H(X₀))g(X₀)(H(Y)f(Y)+(1−H(Y))z−a))≤η. If the probability that all four input bins are at most the reply bin is at least 1−(t−t⁴)−η, then the weighted sum over i in s of w_i E(H(Y)(q_(i+1)(Y)−(1−t))) is at most −η.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_weighted_barrier
    (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (hc : 4*t^3 = 1) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i ∈ s, w i = 1) ∧
    ∀ {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X : Ω → Fin 4 → C)
      (Y : Ω → C) (b : C → ℕ) (k : ℕ) (p q : ℕ → C → ℝ),
      let H := fun x => (if k ≤ b x then (1:ℝ) else 0)
      (∀ o, 0 ≤ d o) → (∑ o, d o = 1) →
      (∀ x, b x ≤ N) →
      (∀ f : C → ℝ, ∑ o, d o * f (X o 0) = ∑ o, d o * f (Y o)) →
      (∑ o, d o * (if k ≤ b (Y o) then (1:ℝ) else 0) = 1-t) →
      (∑ o, d o * (if ∀ i, b (X o i) < k then (1:ℝ) else 0) ≤ t^4) →
      (∀ i : Fin 4, ∀ f : C → ℝ,
        (∑ o, d o * (if ∀ j, j ≠ i → b (X o j) < b (X o i) then f (Y o) else 0)) =
        ∑ o, d o * (if ∀ j, j ≠ 0 → b (X o j) < b (X o 0) then f (Y o) else 0)) →
      (∀ i : Fin 4, i ≠ 0 → ∀ f : C → ℝ, (∀ x, 0 ≤ f x) →
        (∑ o, d o * (if b (X o i) = b (X o 0) then f (X o 0) else 0)) ≤
        (1/30000000000000)*(∑ o, d o * f (X o 0))) →
      (∀ n x, 0 ≤ p n x ∧ p n x ≤ 1) →
      (∀ x, p 0 x = if k ≤ b x then 1 else 0) →
      (∀ n, ∀ f : C → ℝ, (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
        ∑ o, d o * p n (X o 0) * (if k ≤ b (Y o) then f (Y o) else 0)) →
      (∀ x, q 0 x = if k ≤ b x then 1 else 0) →
      (∀ n, ∀ f : C → ℝ, (∑ o, d o * f (X o 0) * q (n+1) (X o 0)) =
        ∑ o, d o * f (X o 0) * q n (Y o)) →
      (∀ n x, 0 ≤ q n x ∧ q n x ≤ 1) →
      (∀ f : C → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        ∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
        ∀ g : C → ℝ, (∀ x, |g x| ≤ 1) →
          (∑ o, d o * (1-H (X o 0)) * g (X o 0) *
             (H (Y o)*f (Y o)+(1-H (Y o))*z-a)) ≤ η) →
      (1-(t-t^4)-η ≤ ∑ o, d o * (if ∀ i, b (X o i) ≤ b (Y o) then (1:ℝ) else 0)) →
      (∑ i ∈ s, w i * ∑ o, d o * H (Y o) * (q (i+1) (Y o)-(1-t))) ≤ -η := by
  classical
  have ht1 : t < 16/25 := by
    by_contra! h
    linarith only [pow_le_pow_left₀ (by norm_num) h 3,hc]
  have ht0 : 0 < t := lt_of_le_of_ne ht (by rintro rfl; norm_num at hc)
  let m := (1/10000:ℝ)^N
  let h := 1-t
  have hh : 0 < h := by unfold h; linarith
  have hh1 : h < 1 := by unfold h; linarith
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨s,W,η,hη,hW,hWs,weights⟩ := condorcet_oblivious_robust_lags h m
    (by unfold h; linarith) hh1 hm
  refine ⟨s,W,η,hη,hW,hWs,?_⟩
  intro Ω C inst d X Y b k p q H hd hs hb stat high low sym coll hp init step qinit forward hq reset score
  let w (x : C) : ℝ := (1/10000:ℝ)^(b x)
  let u (o : Ω) := w (X o 0)
  let v (o : Ω) := if k ≤ b (Y o) then w (Y o) else 0
  let a (o : Ω) := if ∀ j, j ≠ 0 → b (X o j) < b (X o 0) then (1:ℝ) else 0
  let c (o : Ω) := if ∃ j, j ≠ 0 ∧ b (X o j) = b (X o 0) then (1:ℝ) else 0
  let e (o : Ω) := if k ≤ b (Y o) ∧ ¬(∀ i, b (X o i) ≤ b (Y o)) then (1:ℝ) else 0
  let D := ∑ o, d o * e o
  let P (n : ℕ) (o : Ω) := p n (X o 0)
  let Q (n : ℕ) (o : Ω) := w (Y o) * p (n+1) (Y o)
  have hw (x) : 0 ≤ w x := by unfold w; positivity
  have hw' (x) : w x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he (o) : 0 ≤ e o := by unfold e; split <;> norm_num
  have ha (o) : 0 ≤ a o ∧ a o ≤ 1 := by unfold a; split <;> norm_num
  have hcol (o) : 0 ≤ c o ∧ c o ≤ 1 := by unfold c; split <;> norm_num
  have hdom (o) : v o ≤ (a o + c o + 1/10000)*u o+e o := by
    have hu : 0 ≤ u o := hw _
    have ha0 := (ha o).1
    have hc0 := (hcol o).1
    have he0 := he o
    unfold v
    split_ifs with hy
    · by_cases good : ∀ i, b (X o i) ≤ b (Y o)
      · have hi : w (Y o) ≤ u o :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (good 0)
        by_cases hx : ∀ j, j ≠ 0 → b (X o j) < b (X o 0)
        · have hm : a o = 1 := if_pos hx
          rw [hm]
          nlinarith only [hi,hu,he0,mul_nonneg hc0 hu]
        by_cases hc : ∃ j, j ≠ 0 ∧ b (X o j) = b (X o 0)
        · have hm : c o = 1 := if_pos hc
          rw [hm]
          nlinarith only [hi,hu,he0,mul_nonneg ha0 hu]
        push Not at hx
        obtain ⟨j,hj,hx⟩ := hx
        have hs' : b (X o 0) + 1 ≤ b (Y o) :=
          (lt_of_le_of_ne hx (Ne.symm fun h => hc ⟨j,hj,h⟩)).trans_le (good j)
        have hz : w (Y o) ≤ (1/10000:ℝ)^(b (X o 0)+1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hs'
        rw [pow_succ] at hz
        change w (Y o) ≤ u o * (1/10000) at hz
        nlinarith only [hz,he0,mul_nonneg hc0 hu,mul_nonneg ha0 hu]
      · have hm : e o = 1 := if_pos ⟨hy,good⟩
        rw [hm]
        exact le_add_of_nonneg_of_le (by positivity) (hw' _)
    · positivity
  have hc (n) : ∑ o, d o * a o * (Q n o)^4 ≤ (1/4)*∑ o, d o * (Q n o)^4 := by
    let I (o : Ω) (i : Fin 4) := if ∀ j, j ≠ i → b (X o j) < b (X o i)
      then (Q n o)^4 else 0
    have unique (o : Ω) : ∑ i, I o i ≤ (Q n o)^4 := by
      by_cases existsTop : ∃ i, ∀ j, j ≠ i → b (X o j) < b (X o i)
      · obtain ⟨i,hi⟩ := existsTop
        rw [sum_eq_single i]
        · exact le_of_eq (if_pos hi)
        · intro j _ hj
          exact if_neg fun h => (hi j hj).not_gt (h i (Ne.symm hj))
        · simp
      · have h0 (i) : I o i = 0 := if_neg fun h => existsTop ⟨i,h⟩
        simp only [h0, sum_const_zero]
        positivity
    have eq (i) : (∑ o, d o * I o i) = ∑ o, d o * a o * (Q n o)^4 := by
      trans ∑ o, d o * I o 0
      · exact sym i (fun x => (w x * p (n+1) x)^4)
      apply sum_congr rfl
      intro o _
      simp only [I,a]
      split <;> ring
    have h : ∑ i, ∑ o, d o * I o i ≤ ∑ o, d o * (Q n o)^4 := by
      rw [sum_comm]
      exact sum_le_sum fun o _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (unique o) (hd o)
    simp_rw [eq] at h
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    norm_num at h
    linarith only [h]

  have hr (n) : ∑ o, d o * c o * (u o * P n o)^4 ≤
      (1/10000000000000)*∑ o, d o * (u o * P n o)^4 := by
    let S : Finset (Fin 4) := univ.erase 0
    let A (o : Ω) (i : Fin 4) :=
      if b (X o i) = b (X o 0) then (u o * P n o)^4 else 0
    have unionB (o) : c o * (u o * P n o)^4 ≤ ∑ i ∈ S, A o i := by
      have nn (i) (_ : i ∈ S) : 0 ≤ A o i := by unfold A; split <;> positivity
      unfold c
      split_ifs with hx
      · obtain ⟨i,hi,hi'⟩ := hx
        rw [one_mul]
        apply le_trans _ (single_le_sum nn (show i ∈ S from mem_erase.mpr ⟨hi,mem_univ _⟩))
        exact le_of_eq (if_pos hi').symm
      · rw [zero_mul]
        exact sum_nonneg nn
    calc
      _ ≤ ∑ o, ∑ i ∈ S, d o * A o i := by
        apply sum_le_sum
        intro o _
        rw [← mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (unionB o) (hd o)
      _ ≤ ∑ _i ∈ S, (1/30000000000000)*∑ o, d o * (u o * P n o)^4 := by
        rw [sum_comm]
        exact sum_le_sum fun i hi => coll i (mem_erase.mp hi).1
          (fun x => (w x * p n x)^4) (fun x => by positivity)
      _ = _ := by rw [sum_const,show #S=3 by decide,nsmul_eq_mul]; ring
  have hflow (n) : ∑ o, d o * P n o * v o * (Q n o)^3 = ∑ o, d o * (Q n o)^4 := by
    have eq := step n (fun x => w x * (w x * p (n+1) x)^3)
    symm
    refine Eq.trans ?_ (Eq.trans eq ?_)
    · exact sum_congr rfl (fun o _ => by dsimp only [Q]; ring)
    · refine sum_congr rfl fun o _ => ?_
      dsimp only [P,Q,v]
      split <;> ring
  have hstat (n) : ∑ o, d o * (Q n o)^4 = ∑ o, d o * (u o * P (n+1) o)^4 :=
    (stat (fun x => (w x * p (n+1) x)^4)).symm
  have hQ (n o) : 0 ≤ Q n o ∧ Q n o ≤ 1 :=
    ⟨mul_nonneg (hw _) (hp _ _).1,
      (mul_le_of_le_one_right (hw _) (hp _ _).2).trans (hw' _)⟩
  have bound (o : Ω) :
      d o * (if ∀ i, b (X o i) ≤ b (Y o) then (1:ℝ) else 0) + d o * e o ≤
      d o * (if k ≤ b (Y o) then 1 else 0) +
      d o * (if ∀ i, b (X o i) < k then 1 else 0) := by
    have hd0 := hd o
    unfold e
    by_cases hwins : ∀ i, b (X o i) ≤ b (Y o)
    · by_cases hy : k ≤ b (Y o)
      · rw [if_pos hwins,if_pos hy,if_neg (show ¬(k ≤ b (Y o) ∧ ¬ (∀ i, b (X o i) ≤ b (Y o))) from fun h => h.2 hwins)]
        split <;> linarith
      · have hall : ∀ i, b (X o i) < k := fun i => lt_of_le_of_lt (hwins i) (not_le.mp hy)
        simp [hwins,hy,hall]
    · simp only [if_neg hwins]
      split_ifs <;> linarith
  have endB := sum_le_sum (s:=univ) fun o _ => bound o
  rw [sum_add_distrib,sum_add_distrib,high] at endB
  have gap : D ≤ η := by
    unfold D
    linarith only [endB,low,score]
  let R (n : ℕ) := ∑ o, d o * p n (Y o)
  let S (n : ℕ) := if n = 0 then (0:ℝ) else ∑ o, d o * H (Y o) * (q n (Y o)-h)
  have hbH (x) : H x = 0 ∨ H x = 1 := by unfold H; split <;> simp
  have hH (x) : 0 ≤ H x ∧ H x ≤ 1 := by rcases hbH x with a|a <;> simp [a]
  have back (n) (f : C → ℝ) : (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
      ∑ o, d o * p n (X o 0) * (H (Y o) * f (Y o)) := by
    simpa only [H,ite_mul,one_mul,zero_mul] using step n f
  have recu := condorcet_oblivious_approx_recurrence d (fun o => X o 0) Y H p q h η
    hd hs hh.le hh1.le hη.le hbH stat high hp hq init qinit back forward reset
  have ini : R 0 = h := by simpa only [R,init] using high
  have boundR (n) : 0 ≤ R n ∧ R n ≤ h := by
    refine ⟨sum_nonneg fun o _ => mul_nonneg (hd o) (hp n _).1,?_⟩
    cases n with
    | zero => exact ini.le
    | succ n =>
      have key := back n (fun _ => 1)
      simp only [mul_one] at key
      change R (n+1) = _ at key
      rw [key]
      have hb' : (∑ o, d o * H (Y o)) = h := high
      rw [← hb']
      exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hd o) (hp n _).2) (hH _).1
  have boundS (n) : |S n| ≤ 1 := by
    unfold S
    split
    · norm_num
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs.le)
    refine sum_le_sum fun o _ => ?_
    have nn := mul_nonneg (hd o) (hH (Y o)).1
    rw [abs_mul,abs_of_nonneg nn]
    have uq : |q n (Y o)-h| ≤ 1 := abs_le.mpr (by
      constructor <;> linarith only [hh,hh1,(hq n (Y o)).1,(hq n (Y o)).2])
    exact (mul_le_of_le_one_right nn uq).trans (mul_le_of_le_one_right (hd o) (hH _).2)
  have run (r : ℕ) : (m * R r)^4 ≤ (2/125:ℝ)^r + 5*η := by
    have decay := condorcet_oblivious_run_decay d u v a c e P Q D hd hs
      (fun _ => hw _) (fun _ => hw' _) (fun o => by unfold v; split; exact hw _; exact le_rfl)
      (fun _ _ => hp _ _) hQ ha hcol he le_rfl hdom hr hc hflow hstat r
    let z := m * R r
    have hz : 0 ≤ z := mul_nonneg hm.le (boundR r).1
    have lo : z ≤ ∑ o, d o * (u o * P r o) := by
      have mass : ∑ o, d o * P r o = R r := stat (p r)
      unfold z
      rw [← mass,mul_sum]
      refine sum_le_sum fun o _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb (X o 0)))
        (hp r _).1) (hd o)
    have jensen (o : Ω) : 4*z^3*(d o*(u o*P r o)) ≤
        d o*(u o*P r o)^4 + 3*z^4*d o := by
      have hu : 0 ≤ u o := hw _
      have hf : 0 ≤ P r o := (hp r _).1
      have zz := mul_nonneg (hd o) (mul_nonneg (sq_nonneg (u o*P r o-z))
        (show 0 ≤ (u o*P r o)^2+2*(u o*P r o)*z+3*z^2 by positivity))
      linarith only [zz]
    have js := sum_le_sum (s:=univ) fun o _ => jensen o
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs] at js
    change z^4 ≤ _
    linarith only [js, decay, gap, mul_le_mul_of_nonneg_left lo (show 0 ≤ 4*z^3 by positivity)]
  have finalB := weights R S η hη.le le_rfl ini (by simp [S]) boundR boundS run recu
  simpa only [S,Nat.succ_ne_zero,if_false,h] using finalB
