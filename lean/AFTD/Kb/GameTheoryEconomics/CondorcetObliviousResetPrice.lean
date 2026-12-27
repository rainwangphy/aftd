import AFTD.Prelude

/-!
# condorcet_oblivious_reset_price

Topic: social_choice   Node: 212838e6aee4

Provenance: helper lemma. OP-4157, IN-2930. Necessary conditions for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. The fixed point and independent draws are motivated by https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For background on binary renewal correlations see https://doi.org/10.1007/s10955-022-02893-8. This statement concerns stationary transitions, with no claim on arbitrary mixtures of reply laws.

Let d be nonnegative masses on a finite space, X,Y identically distributed under d with values in C, L:C→[0,1] with E L(Y)=t, and e≥0, where E denotes summation against d. Suppose q_n:C→[0,1] satisfy Lq₀=0 and E(f(X) q_(n+1)(X))=E(f(X) q_n(Y)) for every n and real f. For any f:C→[0,1] and b∈[0,1], suppose some a∈[0,1] gives E(L(X) g(X) ((1−L(Y))f(Y)+L(Y)b−a)) ≤ e for every g:C→[−1,1]. At any natural n with E(L(Y)(1−q_n(Y))) ≥ t²−e we have E(L(Y) max(q_n(Y)−(1−t),0)) ≤ (2n+1)e.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_reset_price
    {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X Y : Ω → C)
    (L : C → ℝ) (q : ℕ → C → ℝ) (t e : ℝ)
    (hd : ∀ o, 0 ≤ d o) (he : 0 ≤ e)
    (hL : ∀ x, 0 ≤ L x ∧ L x ≤ 1)
    (stat : ∀ f : C → ℝ, ∑ o, d o * f (X o) = ∑ o, d o * f (Y o))
    (mass : ∑ o, d o * L (Y o) = t)
    (hq : ∀ n x, 0 ≤ q n x ∧ q n x ≤ 1)
    (hq0 : ∀ x, L x * q 0 x = 0)
    (forward : ∀ n, ∀ f : C → ℝ, (∑ o, d o * f (X o) * q (n+1) (X o)) =
      ∑ o, d o * f (X o) * q n (Y o))
    (reset : ∀ f : C → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ g : C → ℝ, (∀ x, |g x| ≤ 1) →
        (∑ o, d o * L (X o) * g (X o) *
           ((1-L (Y o))*f (Y o)+L (Y o)*b-a)) ≤ e)
    (n : ℕ) (pair : t^2 - e ≤ ∑ o, d o * L (Y o) * (1 - q n (Y o))) :
    (∑ o, d o * L (Y o) * max (q n (Y o)-(1-t)) 0) ≤ (2*(n:ℝ)+1)*e := by
  classical
  have approx (m : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (∑ o, d o * L (Y o) * |q m (Y o) - b|) ≤ (m:ℝ)*e := by
    induction m with
    | zero =>
      refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have z (o : Ω) : d o * L (Y o) * |q 0 (Y o) - 0| = 0 := by
        rw [sub_zero,abs_of_nonneg (hq 0 _).1,mul_assoc,hq0,mul_zero]
      simp only [z,sum_const_zero,Nat.cast_zero,zero_mul,le_refl]
    | succ m ih =>
      obtain ⟨b,hb,hb',eb⟩ := ih
      obtain ⟨a,ha,ha',ea⟩ := reset (q m) (hq m) b hb hb'
      refine ⟨a,ha,ha',?_⟩
      let g (x : C) : ℝ := if a ≤ q (m+1) x then 1 else -1
      have hg (x : C) : |g x| ≤ 1 := by unfold g; split <;> norm_num
      have eq (x : C) : |q (m+1) x - a| = g x * (q (m+1) x - a) := by
        unfold g
        split_ifs with h
        · rw [abs_of_nonneg (sub_nonneg.mpr h),one_mul]
        · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h)),neg_one_mul]
      have rewrite_sum :
          (∑ o, d o * L (Y o) * |q (m+1) (Y o) - a|) =
          ∑ o, d o * L (X o) * g (X o) * (q m (Y o)-a) := by
        have st := stat (fun x => L x * |q (m+1) x - a|)
        simp only [← mul_assoc] at st
        rw [← st]
        simp only [eq,← mul_assoc,mul_sub,sum_sub_distrib]
        have fr := forward m (fun x => L x * g x)
        simp only [← mul_assoc] at fr
        rw [fr]
      have pt (o : Ω) : d o * L (X o) * g (X o) * (q m (Y o)-a) ≤
          d o * L (X o) * g (X o) * ((1-L (Y o))*q m (Y o)+L (Y o)*b-a) +
          d o * L (Y o) * |q m (Y o) - b| := by
        have bnd : L (X o) * g (X o) * (q m (Y o)-b) ≤ |q m (Y o)-b| := by
          apply le_trans (le_abs_self _)
          rw [abs_mul, abs_mul, abs_of_nonneg (hL _).1]
          exact mul_le_of_le_one_left (abs_nonneg _)
            ((mul_le_of_le_one_right (hL _).1 (hg _)).trans (hL _).2)
        linarith only [mul_le_mul_of_nonneg_left bnd (mul_nonneg (hd o) (hL (Y o)).1)]
      rw [rewrite_sum,Nat.cast_succ]
      have s := sum_le_sum (s:=univ) fun o _ => pt o
      rw [sum_add_distrib] at s
      linarith only [s,ea g hg,eb]
  obtain ⟨a,_,_,ea⟩ := approx n
  have diff : t * (a-(1-t)) ≤ e + (n:ℝ)*e := by
    have z := sum_le_sum (s:=univ) fun o _ =>
      mul_le_mul_of_nonneg_left (neg_le_abs (q n (Y o)-a)) (mul_nonneg (hd o) (hL (Y o)).1)
    simp only [mul_sub, mul_neg, mul_one,sum_neg_distrib,sum_sub_distrib,← sum_mul,mass] at z pair
    linarith only [z,ea,pair]
  have z (o : Ω) : d o * L (Y o) * max (q n (Y o)-(1-t)) 0 ≤
      d o * L (Y o) * |q n (Y o) - a| + d o * L (Y o) * max (a-(1-t)) 0 := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hd o) (hL _).1)
    exact max_le (by linarith [le_abs_self (q n (Y o) - a),le_max_left (a-(1-t)) 0])
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  have s := sum_le_sum (s:=univ) fun o _ => z o
  rw [sum_add_distrib,← sum_mul,mass] at s
  rcases le_total (a-(1-t)) 0 with h|h
  · rw [max_eq_right h,mul_zero] at s
    linarith only [s,ea,he,show 0 ≤ (n:ℝ)*e by positivity]
  · rw [max_eq_left h] at s
    linarith only [s,ea,diff]
