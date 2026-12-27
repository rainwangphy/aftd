import AFTD.Prelude

/-!
# condorcet_oblivious_approx_recurrence

Topic: social_choice   Node: d8ebb6e135dc

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

On a finite probability space of masses d, let X,Y take values in C with the same law, H be a zero-one function on C with E H(Y)=h in [0,1], and e≥0. Let p_n,q_n on C take values in [0,1] with p_0=q_0=H. For every n and real f on C assume E(p_(n+1)(Y)f(Y))=E(p_n(X)H(Y)f(Y)) and E(f(X)q_(n+1)(X))=E(f(X)q_n(Y)). For each f:C→[0,1] and b in [0,1] suppose some a in [0,1] satisfies E((1−H(X))g(X)(H(Y)f(Y)+(1−H(Y))b−a))≤e for all g:C→[−1,1]. Write P_i=E p_i(Y), Q_0=0, Q_i=E(H(Y)(q_i(Y)−h)) at positive i, and c_n for the sum of Q_i P_(n−i) from i zero through n. Then for every natural n, |Q_(n+1)+c_n−c_(n+1)−(1−h)(P_(n+1)−h P_n)|≤2(n+1)^2 e.
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_approx_recurrence
    {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X Y : Ω → C)
    (H : C → ℝ) (p q : ℕ → C → ℝ) (h e : ℝ)
    (hd : ∀ o, 0 ≤ d o) (hs : ∑ o, d o = 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (he : 0 ≤ e)
    (hH : ∀ x, H x = 0 ∨ H x = 1)
    (stat : ∀ f : C → ℝ, ∑ o, d o * f (X o) = ∑ o, d o * f (Y o))
    (high : ∑ o, d o * H (Y o) = h)
    (hp : ∀ n x, 0 ≤ p n x ∧ p n x ≤ 1)
    (hq : ∀ n x, 0 ≤ q n x ∧ q n x ≤ 1)
    (hp0 : ∀ x, p 0 x = H x) (hq0 : ∀ x, q 0 x = H x)
    (back : ∀ n, ∀ f : C → ℝ, (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
      ∑ o, d o * p n (X o) * (H (Y o) * f (Y o)))
    (forward : ∀ n, ∀ f : C → ℝ, (∑ o, d o * f (X o) * q (n+1) (X o)) =
      ∑ o, d o * f (X o) * q n (Y o))
    (reset : ∀ f : C → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ g : C → ℝ, (∀ x, |g x| ≤ 1) →
        (∑ o, d o * (1-H (X o)) * g (X o) *
           (H (Y o)*f (Y o)+(1-H (Y o))*b-a)) ≤ e)
    (n : ℕ) :
    let P := fun (i : ℕ) => ∑ o, d o * p i (Y o)
    let Q := fun (i : ℕ) => if i = 0 then (0 : ℝ) else ∑ o, d o * H (Y o) * (q i (Y o)-h)
    |Q (n+1) + (∑ i ∈ range (n+1), Q i * P (n-i)) -
        (∑ i ∈ range (n+2), Q i * P (n+1-i)) - (1-h)*(P (n+1)-h*P n)| ≤
      2*((n:ℝ)+1)^2*e := by
  classical
  intro P Q
  let L (x : C) := 1 - H x
  have hL (x : C) : 0 ≤ L x ∧ L x ≤ 1 := by
    rcases hH x with h0|h1
    · simp [L,h0]
    · simp [L,h1]
  have lq (x : C) : L x * q 0 x = 0 := by
    rcases hH x with h0|h1
    · simp [L,hq0,h0]
    · simp [L,hq0,h1]
  have resetL (f : C → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
      (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ ∀ g : C → ℝ, (∀ x, |g x| ≤ 1) →
        (∑ o, d o * L (X o) * g (X o) * ((1-L (Y o))*f (Y o)+L (Y o)*b-a)) ≤ e := by
    simpa only [L,sub_sub_cancel] using reset f hf b hb hb'
  -- A constant on the low set approximates q_m with weighted error at most m e.
  have approx (m : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (∑ o, d o * L (Y o) * |q m (Y o) - b|) ≤ (m:ℝ)*e := by
    induction m with
    | zero =>
      refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have z (o : Ω) : d o * L (Y o) * |q 0 (Y o) - 0| = 0 := by
        rw [sub_zero,abs_of_nonneg (hq 0 _).1,mul_assoc,lq,mul_zero]
      simp only [z,sum_const_zero,Nat.cast_zero,zero_mul,le_refl]
    | succ m ih =>
      obtain ⟨b,hb,hb',eb⟩ := ih
      obtain ⟨a,ha,ha',ea⟩ := resetL (q m) (hq m) b hb hb'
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
  let M (i j : ℕ) := ∑ o, d o * p i (Y o) * (q j (Y o)-h)
  have mean (j : ℕ) : (∑ o, d o * q j (Y o)) = h := by
    induction j with
    | zero => simpa only [hq0] using high
    | succ j ih =>
      rw [← stat (q (j+1))]
      have a := forward j (fun _ => 1)
      simp only [mul_one] at a
      exact a.trans ih
  have mass : (∑ o, d o * L (Y o)) = 1-h := by
    simp only [L,mul_sub,mul_one,sum_sub_distrib,hs,high]
  have pzero : P 0 = h := by simpa only [P,hp0] using high
  have qzero : Q 0 = 0 := by simp [Q]
  have pmean (i : ℕ) : (∑ o, d o * p i (X o)) = P i := stat (p i)
  have pstep (i : ℕ) : P (i+1) = ∑ o, d o * p i (X o) * H (Y o) := by
    simpa only [P,mul_one] using back i (fun _ => 1)
  have loss (i : ℕ) : (∑ o, d o * p i (X o) * L (Y o)) = P i - P (i+1) := by
    simp only [L,mul_sub,mul_one,sum_sub_distrib]
    rw [pmean i,← pstep i]
  have lossBounds (i : ℕ) : 0 ≤ P i - P (i+1) ∧ P i - P (i+1) ≤ 1 := by
    rw [← loss i]
    refine ⟨sum_nonneg (fun o _ => mul_nonneg
      (mul_nonneg (hd o) (hp i (X o)).1) (hL (Y o)).1), ?_⟩
    refine le_trans ?_ hs.le
    exact sum_le_sum (fun o _ =>
      (mul_le_of_le_one_right (mul_nonneg (hd o) (hp i (X o)).1) (hL (Y o)).2).trans
        (mul_le_of_le_one_right (hd o) (hp i (X o)).2))
  have shift (i j : ℕ) : M i (j+1) = ∑ o, d o * p i (X o) * (q j (Y o)-h) := by
    unfold M
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    rw [← stat (p i),← forward j (p i)]
    congr 1
    simpa only [mul_assoc] using (stat (fun x => p i x * q (j+1) x)).symm
  have startM (j : ℕ) : M 0 (j+1) = Q (j+1) := by simp [M,Q,hp0]
  have endM (i : ℕ) : M i 1 = P (i+1)-h*P i := by
    change M i (0+1) = _
    rw [shift i 0]
    simp only [hq0,mul_sub,sum_sub_distrib,← sum_mul]
    rw [pmean i,← pstep i,mul_comm (P i) h]
  have qlow (j : ℕ) :
      (∑ o, d o * L (Y o) * (q (j+1) (Y o)-h)) = -Q (j+1) := by
    have z : (∑ o, d o * (q (j+1) (Y o)-h)) = 0 := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,mean,hs,one_mul,sub_self]
    apply eq_neg_of_add_eq_zero_left
    rw [← startM j]
    unfold M
    rw [← sum_add_distrib,← z]
    refine sum_congr rfl (fun o _ => ?_)
    rw [hp0]
    unfold L
    ring
  have deltaM (i j : ℕ) : M i (j+1) - M (i+1) j =
      ∑ o, d o * p i (X o) * L (Y o) * (q j (Y o)-h) := by
    rw [shift]
    unfold M
    rw [back i (fun x => q j x - h), ← sum_sub_distrib]
    refine sum_congr rfl (fun o _ => ?_)
    unfold L
    ring
  -- Center the incoming weight on the low set. This costs no division by 1-h.
  have estimate (i j : ℕ) :
      |(1-h)*(M i (j+1+1)-M (i+1) (j+1)) + (P i-P (i+1))*Q (j+1)| ≤
        ((j:ℝ)+1)*e := by
    obtain ⟨b,_,_,eb⟩ := approx (j+1)
    let T (o : Ω) := (1-h)*p i (X o) - (P i-P (i+1))
    have normT (o : Ω) : |T o| ≤ 1 := by
      have lo := mul_nonneg (sub_nonneg.mpr hh') (hp i (X o)).1
      have hi := (mul_le_of_le_one_right (sub_nonneg.mpr hh') (hp i (X o)).2)
      unfold T
      rw [abs_le]
      constructor <;> linarith only [lo,hi,hh,(lossBounds i).1,(lossBounds i).2]
    have balance : (∑ o, d o * L (Y o) * T o) = 0 := by
      calc
        _ = (1-h)*(∑ o, d o * p i (X o) * L (Y o)) -
            (P i-P (i+1))*(∑ o, d o * L (Y o)) := by
          rw [mul_sum,mul_sum,← sum_sub_distrib]
          refine sum_congr rfl (fun o _ => ?_)
          unfold T
          ring
        _ = 0 := by rw [loss,mass]; ring
    have factor : (1-h)*(M i (j+1+1)-M (i+1) (j+1)) + (P i-P (i+1))*Q (j+1) =
        ∑ o, d o * L (Y o) * T o * (q (j+1) (Y o)-b) := by
      calc
        _ = (1-h)*(∑ o, d o * p i (X o) * L (Y o) * (q (j+1) (Y o)-h)) -
            (P i-P (i+1))*(∑ o, d o * L (Y o) * (q (j+1) (Y o)-h)) := by
          rw [deltaM i (j+1),qlow j]
          ring
        _ = ∑ o, d o * L (Y o) * T o * (q (j+1) (Y o)-h) := by
          rw [mul_sum,mul_sum,← sum_sub_distrib]
          refine sum_congr rfl (fun o _ => ?_)
          unfold T
          ring
        _ = _ := by simp only [mul_sub,sum_sub_distrib,← sum_mul,balance,zero_mul]
    rw [factor]
    rw [Nat.cast_succ] at eb
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ eb)
    refine sum_le_sum (fun o _ => ?_)
    have w := mul_nonneg (hd o) (hL (Y o)).1
    rw [abs_mul,abs_mul,abs_of_nonneg w]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right w (normT o)) (abs_nonneg _)
  -- Sum the diagonal differences in order of increasing second index.
  let F (j : ℕ) := M (n-j) (j+1)
  let D (j : ℕ) := (1-h)*(F (j+1)-F j) +
    (Q (j+1)*P (n-(j+1)) - Q (j+1)*P (n+1-(j+1)))
  have localBound (j : ℕ) (hj : j ∈ range n) : |D j| ≤ ((n:ℝ)+1)*e := by
    have hj' := mem_range.mp hj
    have bound := estimate (n-(j+1)) j
    rw [show n-(j+1)+1 = n-j by omega, mul_comm (P (n-(j+1))-P (n-j)) (Q (j+1))] at bound
    unfold D F
    rw [show n+1-(j+1) = n-j by omega, ← mul_sub (Q (j+1))]
    refine bound.trans (mul_le_mul_of_nonneg_right ?_ he)
    have le : (j:ℝ) ≤ n := by exact_mod_cast hj'.le
    linarith only [le]
  have tel : Q (n+1) + (∑ i ∈ range (n+1), Q i * P (n-i)) -
      (∑ i ∈ range (n+2), Q i * P (n+1-i)) - (1-h)*(P (n+1)-h*P n) =
      ∑ j ∈ range n, D j := by
    have first : F 0 = P (n+1)-h*P n := by simpa only [F,Nat.sub_zero,Nat.zero_add] using endM n
    have last : F n = Q (n+1) := by unfold F; rw [Nat.sub_self,startM]
    rw [sum_range_succ' (fun i => Q i * P (n-i)) n,
      sum_range_succ (fun i => Q i * P (n+1-i)) (n+1),
      sum_range_succ' (fun i => Q i * P (n+1-i)) n]
    simp only [Nat.sub_self,pzero,qzero,zero_mul,add_zero]
    unfold D
    rw [sum_add_distrib,← mul_sum,sum_range_sub F,last,first,sum_sub_distrib]
    ring
  rw [tel]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum localBound).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  have h₁ : (n:ℝ) ≤ (n:ℝ)+1 := by linarith
  have h₂ : 0 ≤ (n:ℝ)+1 := by positivity
  calc
    _ ≤ ((n:ℝ)+1)*(((n:ℝ)+1)*e) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg h₂ he)
    _ ≤ 2*((n:ℝ)+1)^2*e := by linarith only [mul_nonneg (sq_nonneg ((n:ℝ)+1)) he]
