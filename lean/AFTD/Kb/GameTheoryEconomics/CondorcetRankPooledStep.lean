import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankPooledPrices

/-!
# condorcet_rank_pooled_step

Topic: social_choice   Node: f17459b83028

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/pooled.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

Let t m n be natural numbers, p c d real lists, i j functions from pairs of naturals to naturals, v w real tables and Y X real functions of three natural arguments. Assume RankShare.Inputs t m n p c d i j v w Y X. Then the sum over z below t of p z times RankShare.both RankShare.payL c d m n (v z) (w z) (Y z) (X z) is at least .111. The analogous sum using RankShare.payH instead is at least .3.
-/

open Finset

namespace RankShare

structure Flags (n : ℕ) (w : ℕ → ℝ) (X : ℕ → ℕ → ℝ) (q : ℕ → ℝ) : Prop where
  nn : ∀ a<n, 0 ≤ w a
  tot : (∑ a ∈ range n, w a) = 1
  bit : ∀ a<n, ∀ k<4, X a k = 0 ∨ X a k = 1
  first : ∀ k<4, (∑ a ∈ range n, w a * X a k) = q k
  lower : ∀ s ⊆ range 4, (∏ k ∈ s, q k) ≤ ∑ a ∈ range n, w a * ∏ k ∈ s, X a k

lemma Flags.affine {n : ℕ} {w : ℕ → ℝ} {X : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (F : Flags n w X q) (a b : ℕ → ℝ) (ha : ∀ k<4, 0 ≤ a k) (hb : ∀ k<4, 0 ≤ b k) :
    (∏ k ∈ range 4, (a k + b k*q k)) ≤
      ∑ j ∈ range n, w j * ∏ k ∈ range 4, (a k + b k*X j k) := by
  simp only [Finset.prod_add, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [sum_comm (s := range n)]
  refine sum_le_sum fun s hs => ?_
  have h : s ⊆ range 4 := mem_powerset.mp hs
  have t : range 4 \ s ⊆ range 4 := sdiff_subset
  have A : 0 ≤ ∏ k ∈ s, a k := prod_nonneg fun k hk => ha _ (mem_range.mp (h hk))
  have B : 0 ≤ ∏ k ∈ range 4 \ s, b k := prod_nonneg fun k hk => hb _ (mem_range.mp (t hk))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.lower _ t) B) A)
  rw [mul_sum, mul_sum]
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

lemma jensen (n : ℕ) (p : ℕ → ℝ) (hp : ∀ a<n, 0 ≤ p a)
    (tot : (∑ a ∈ range n, p a)=1) (l : ℕ → ℕ → ℝ) :
    Real.exp (∑ k ∈ range 4, ∑ a ∈ range n, p a*l a k) ≤
      ∑ a ∈ range n, p a * ∏ k ∈ range 4, Real.exp (l a k) := by
  let f a := ∑ k ∈ range 4, l a k
  let t := ∑ a ∈ range n, p a*f a
  have eq : (∑ k ∈ range 4, ∑ a ∈ range n, p a*l a k) = t := by
    rw [sum_comm]
    simp only [t,f,mul_sum]
  rw [eq]
  calc
    _ = ∑ a ∈ range n, p a * (Real.exp t * (f a - t + 1)) := by
      simp only [← mul_assoc, mul_add, mul_sub, ← sum_add_distrib, ← sum_sub_distrib]
      simp_rw [show ∀ a, p a * Real.exp t * f a = p a * f a * Real.exp t from
        fun _ => by ring]
      simp only [sum_add_distrib,sum_sub_distrib,mul_one,← sum_mul,tot]
      change _ = t * _ - _ + _
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (hp _ (mem_range.mp ha))
      apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f a - t))
        (Real.exp_pos t).le)
      rw [← Real.exp_add,add_sub_cancel,show f a = ∑ k ∈ range 4, l a k from rfl,Real.exp_sum]

noncomputable def payL (c d y x : ℝ) : ℝ :=
  (1-y)*(9/14) + y * RankPool.low (c*x) d
noncomputable def payH (c d y x : ℝ) : ℝ :=
  RankPool.high (y * (d+(1-d)*(c*x)))

lemma pair {n : ℕ} {w : ℕ → ℝ} {X : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (F : Flags n w X q) (c d y : ℕ → ℝ)
    (hc : ∀ k<4, 0 ≤ c k) (hd : ∀ k<4, 0 ≤ d k ∧ d k ≤ 1)
    (hy : ∀ k<4, y k = 0 ∨ y k = 1) :
    (∏ k ∈ range 4, payL (c k) (d k) (y k) (q k)) ≤
      ∑ j ∈ range n, w j * ∏ k ∈ range 4, payL (c k) (d k) (y k) (X j k) ∧
    (∏ k ∈ range 4, payH (c k) (d k) (y k) (q k)) ≤
      ∑ j ∈ range n, w j * ∏ k ∈ range 4, payH (c k) (d k) (y k) (X j k) := by
  let b k := (1-d k)*(9/14)+d k*(7/27)
  have Y : ∀ k<4, 0 ≤ y k ∧ y k ≤ 1 := fun k h => by
    rcases hy k h with e|e <;> norm_num [e]
  constructor
  · let a k := (1-y k)*(9/14)+y k*b k
    let e k := y k*c k*(1-b k)
    have E (k : ℕ) (x : ℝ) : payL (c k) (d k) (y k) x = a k + e k*x := by
      unfold payL RankPool.low a e b
      ring
    simp_rw [E]
    apply F.affine
    · intro k hk
      obtain ⟨yp,yu⟩ := Y _ hk
      obtain ⟨dp,du⟩ := hd _ hk
      have yb := sub_nonneg.mpr yu
      have db := sub_nonneg.mpr du
      unfold a b
      positivity
    · intro k hk
      exact mul_nonneg (mul_nonneg (Y k hk).1 (hc k hk))
        (by unfold b; linarith only [(hd k hk).1])
  · let a k := 9/14+(1-9/14)*(y k*d k)
    let e k := (1-9/14)*y k*(1-d k)*c k
    have E (k : ℕ) (x : ℝ) : payH (c k) (d k) (y k) x = a k + e k*x := by
      unfold payH RankPool.high a e
      ring
    simp_rw [E]
    apply F.affine
    · intro k hk
      have := (Y k hk).1
      have := (hd k hk).1
      unfold a
      positivity
    · intro k hk
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Y k hk).1)
        (sub_nonneg.mpr (hd k hk).2)) (hc k hk)

end RankShare

open Finset
namespace RankShare

noncomputable def both (F : ℝ → ℝ → ℝ → ℝ → ℝ) (c d : ℕ → ℝ)
    (m n : ℕ) (v w : ℕ → ℝ) (Y X : ℕ → ℕ → ℝ) :=
  ∑ a ∈ range m, v a * ∑ b ∈ range n, w b *
    ∏ k ∈ range 4, F (c k) (d k) (Y a k) (X b k)

lemma conditional (i j : ℕ → ℕ) (c d : ℕ → ℝ)
    (m n : ℕ) (v w : ℕ → ℝ) (Y X : ℕ → ℕ → ℝ)
    (hc : ∀ k<4, 0 ≤ c k ∧ c k ≤ 1) (hd : ∀ k<4, 0 ≤ d k ∧ d k ≤ 1)
    (Fy : Flags m v Y (fun k => RankPool.P (j k)))
    (Fx : Flags n w X (fun k => (7/27)^i k)) :
    (∏ k ∈ range 4, Real.exp (RankPool.credit (i k) (j k) (c k) (d k))) ≤
      both payL c d m n v w Y X ∧
    (∏ k ∈ range 4, Real.exp (RankPool.creditHigh (i k) (j k) (c k) (d k))) ≤
      both payH c d m n v w Y X := by
  let q (k : ℕ) := (7/27:ℝ)^i k
  let u k := RankPool.low (c k*q k) (d k)
  let r : ℝ := 9/14
  have cp : ∀ k<4, 0 ≤ c k := fun k h => (hc k h).1
  have qp (k : ℕ) : 0 < q k := by unfold q; positivity
  have pp (k : ℕ) : 0 < RankPool.P (j k) := by unfold RankPool.P; positivity
  have A (a : ℕ) (ha : a < m) := pair Fx c d (Y a) cp hd (Fy.bit a ha)
  constructor
  · let l a k := Y a k * Real.log (u k)+(1-Y a k)*Real.log r
    have up (k : ℕ) (h : k<4) : 0 < u k := by
      have x := mul_nonneg (cp _ h) (qp k).le
      have e := mul_le_one₀ (hc k h).2 (qp k).le
        (show q k ≤ 1 by unfold q; exact pow_le_one₀ (by norm_num) (by norm_num))
      have f := (hd k h).1
      have g := sub_nonneg.mpr (hd k h).2
      unfold u RankPool.low
      rcases e.eq_or_lt with z|z
      · rw [z]; norm_num
      have hz := sub_pos.mpr z
      rcases f.eq_or_lt with b|b
      · rw [← b]
        linarith only [x]
      positivity
    have ident (k : ℕ) (h : k<4) :
        RankPool.credit (i k) (j k) (c k) (d k) =
        ∑ a ∈ range m, v a*l a k := by
      change RankPool.P (j k)*Real.log (u k)+(1-RankPool.P (j k))*Real.log r=_
      simp only [l,mul_add,← mul_assoc,mul_sub,mul_one,sum_add_distrib,
        ← sum_mul,sum_sub_distrib,Fy.first k h,Fy.tot]
    calc
      _ = Real.exp (∑ k ∈ range 4, ∑ a ∈ range m, v a*l a k) := by
        rw [← Real.exp_sum]
        exact congrArg Real.exp (sum_congr rfl fun k h => ident k (mem_range.mp h))
      _ ≤ _ := by
        apply le_trans (jensen m v Fy.nn Fy.tot l)
        apply sum_le_sum
        intro a ha
        have h := mem_range.mp ha
        apply mul_le_mul_of_nonneg_left _ (Fy.nn a h)
        apply le_trans _ (A a h).1
        apply le_of_eq
        apply prod_congr rfl
        intro k hk
        have b := mem_range.mp hk
        change Real.exp (l a k) = payL (c k) (d k) (Y a k) (q k)
        unfold l payL
        rcases Fy.bit a h k b with e|e
        · simp only [e,zero_mul,sub_zero,one_mul,zero_add,add_zero,r]
          exact Real.exp_log (by norm_num)
        · simp only [e,one_mul,sub_self,zero_mul,zero_add,add_zero]
          exact Real.exp_log (up k b)
  · let b k := (1-r)*(d k+(1-d k)*(c k*q k))
    have bp : ∀ k<4, 0 ≤ b k := by
      intro k h
      have D := (hd k h).1
      have E := sub_nonneg.mpr (hd k h).2
      have C := cp k h
      have Q := qp k
      unfold b r
      positivity
    calc
      _ = ∏ k ∈ range 4, (r + b k * RankPool.P (j k)) := by
        apply prod_congr rfl
        intro k hk
        have z := mem_range.mp hk
        have h1 := bp k z
        have h2 := pp k
        have ep : 0 < r + b k * RankPool.P (j k) :=
          add_pos_of_pos_of_nonneg (by unfold r; norm_num) (mul_nonneg h1 h2.le)
        unfold RankPool.creditHigh RankPool.high
        convert Real.exp_log ep using 2 <;> unfold b r q <;> ring
      _ ≤ _ := by
        apply le_trans (Fy.affine (fun _ => r) b (fun _ _ => by unfold r; norm_num) bp)
        apply sum_le_sum
        intro a ha
        have h := mem_range.mp ha
        apply mul_le_mul_of_nonneg_left _ (Fy.nn a h)
        apply le_trans _ (A a h).2
        apply le_of_eq
        apply prod_congr rfl
        intro k _
        unfold payH RankPool.high b r q
        ring

end RankShare

open Finset

namespace RankShare

lemma combine (l : ℕ → ℕ → ℝ) (s : ℝ) (n : ℕ) (p f : ℕ → ℝ)
    (hp : ∀ a<n, 0 ≤ p a) (tot : (∑ a ∈ range n, p a) = 1)
    (hs : 0 < s) (cond : ∀ a<n, (∏ k ∈ range 4, Real.exp (l a k)) ≤ f a)
    (charge : ∀ k<4, Real.log s ≤ 4*∑ a ∈ range n, p a*l a k) :
    s ≤ ∑ a ∈ range n, p a*f a := by
  have H : Real.log s ≤ ∑ k ∈ range 4, ∑ a ∈ range n, p a*l a k := by
    have A := sum_le_sum (s := range 4) (fun k hk => charge k (mem_range.mp hk))
    rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at A
    norm_num at A
    linarith only [A]
  calc
    _ = Real.exp (Real.log s) := (Real.exp_log hs).symm
    _ ≤ _ := Real.exp_le_exp.mpr H
    _ ≤ _ := jensen n p hp tot l
    _ ≤ _ := sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (cond a (mem_range.mp ha)) (hp a (mem_range.mp ha))

structure Inputs (t m n : ℕ) (p c d : ℕ → ℝ) (i j : ℕ → ℕ → ℕ)
    (v w : ℕ → ℕ → ℝ) (Y X : ℕ → ℕ → ℕ → ℝ) : Prop where
  nn : ∀ z<t, 0 ≤ p z
  tot : (∑ z ∈ range t, p z) = 1
  hc : ∀ k<4, 0 ≤ c k ∧ c k ≤ 1
  hd : ∀ k<4, 0 ≤ d k ∧ d k ≤ 1
  size : ∀ k<4, ∀ z<t, i z k + j z k ≤ 4
  mi : ∀ k<4, (∑ z ∈ range t, p z*i z k) = 0.756
  mj : ∀ k<4, (∑ z ∈ range t, p z*j z k) = 2.8
  fracLow : ∀ k<4, c k * (∑ z ∈ range t, p z*RankPool.U (i z k) (j z k)) = 0.111
  fracMid : ∀ k<4, d k * ((∑ z ∈ range t, p z*RankPool.P (j z k))-0.111) = 0.189
  high : ∀ z<t, Flags m (v z) (Y z) (fun k => RankPool.P (j z k))
  middle : ∀ z<t, Flags n (w z) (X z) (fun k => (7/27)^i z k)

end RankShare

theorem condorcet_rank_pooled_step (t m n : ℕ) (p c d : ℕ → ℝ) (i j : ℕ → ℕ → ℕ)
    (v w : ℕ → ℕ → ℝ) (Y X : ℕ → ℕ → ℕ → ℝ)
    (I : RankShare.Inputs t m n p c d i j v w Y X) :
    0.111 ≤ ∑ z ∈ range t, p z * RankShare.both RankShare.payL c d m n (v z) (w z) (Y z) (X z) ∧
    0.3 ≤ ∑ z ∈ range t, p z * RankShare.both RankShare.payH c d m n (v z) (w z) (Y z) (X z) := by
  have A (z : ℕ) (hz : z<t) := RankShare.conditional (i z) (j z) c d m n
    (v z) (w z) (Y z) (X z) I.hc I.hd (I.high z hz) (I.middle z hz)
  have B (k : ℕ) (hk : k<4) := condorcet_rank_pooled_prices t (fun z => i z k)
    (fun z => j z k) p (c k) (d k) (I.size k hk) I.nn I.tot (I.mi k hk) (I.mj k hk)
    (I.hc k hk) (I.hd k hk) (I.fracLow k hk) (I.fracMid k hk)
  exact ⟨RankShare.combine (fun z k => RankPool.credit (i z k) (j z k) (c k) (d k))
          _ t p _ I.nn I.tot (by norm_num) (fun z h => (A z h).1) (fun k h => (B k h).1),
    RankShare.combine (fun z k => RankPool.creditHigh (i z k) (j z k) (c k) (d k))
          _ t p _ I.nn I.tot (by norm_num) (fun z h => (A z h).2) (fun k h => (B k h).2)⟩
