import AFTD.Prelude

/-!
# condorcet_oblivious_path_price

Topic: social_choice   Node: 55705f6b76bf

Provenance: helper lemma. OP-4157, IN-2930. Necessary conditions for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. The fixed point and independent draws are motivated by https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For background on binary renewal correlations see https://doi.org/10.1007/s10955-022-02893-8. This statement concerns stationary transitions, with no claim on arbitrary mixtures of reply laws.

On a finite probability space with masses d take identically distributed X,Y in C and a function H≤1 with E H(Y)=h in [0,1]. For n≥0 take functions p_n in [0,1] and real q_n on C with p₀=q₀=H. For every real f on C assume E(p_(n+1)(Y) f(Y)) = E(p_n(X) H(Y) f(Y)) and E(f(X) q_(n+1)(X)) = E(f(X) q_n(Y)). If e≥0 and E((1−H(Y)) max(q_n(Y)−h,0)) ≤ e for every n≤r, then E p_r(Y) ≥ h^(r+1)−r² e.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_path_price
    {Ω C : Type} [Fintype Ω] (d : Ω → ℝ) (X Y : Ω → C)
    (H : C → ℝ) (p q : ℕ → C → ℝ) (h e : ℝ) (r : ℕ)
    (hd : ∀ o, 0 ≤ d o) (hs : ∑ o, d o = 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (he : 0 ≤ e)
    (hH : ∀ x, H x ≤ 1)
    (stat : ∀ f : C → ℝ, ∑ o, d o * f (X o) = ∑ o, d o * f (Y o))
    (high : ∑ o, d o * H (Y o) = h)
    (hp : ∀ n x, 0 ≤ p n x ∧ p n x ≤ 1)
    (hp0 : ∀ x, p 0 x = H x) (hq0 : ∀ x, q 0 x = H x)
    (back : ∀ n, ∀ f : C → ℝ, (∑ o, d o * p (n+1) (Y o) * f (Y o)) =
      ∑ o, d o * p n (X o) * (H (Y o) * f (Y o)))
    (forward : ∀ n, ∀ f : C → ℝ, (∑ o, d o * f (X o) * q (n+1) (X o)) =
      ∑ o, d o * f (X o) * q n (Y o))
    (price : ∀ n, n ≤ r → (∑ o, d o * (1-H (Y o)) * max (q n (Y o)-h) 0) ≤ e) :
    h^(r+1) - (r:ℝ)^2*e ≤ ∑ o, d o * p r (Y o) := by
  classical
  let A (n : ℕ) := ∑ o, d o * p n (Y o)
  let M (n j : ℕ) := ∑ o, d o * p n (Y o) * (q j (Y o) - h)
  have mean (j : ℕ) : (∑ o, d o * q j (Y o)) = h := by
    induction j with
    | zero => simpa only [hq0] using high
    | succ j ih =>
      rw [← stat (q (j+1))]
      have a := forward j (fun _ => 1)
      simp only [mul_one] at a
      exact a.trans ih
  have low (n : ℕ) (hn : n ≤ r) : -e ≤ M 0 n := by
    have z : (∑ o, d o * (q n (Y o) - h)) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, mean, hs, one_mul, sub_self]
    have bound (o : Ω) :
        d o * (q n (Y o) - h) ≤ d o * p 0 (Y o) * (q n (Y o)-h) +
        d o * (1-H (Y o)) * max (q n (Y o)-h) 0 := by
      rw [hp0]
      have u := mul_le_mul_of_nonneg_left (le_max_left (q n (Y o)-h) 0)
        (mul_nonneg (hd o) (sub_nonneg.mpr (hH (Y o))))
      linarith only [u]
    have sum := sum_le_sum (s:=univ) fun o _ => bound o
    rw [z, sum_add_distrib] at sum
    unfold M
    linarith only [sum, price n hn]
  have step (n j : ℕ) (hj : j ≤ r) : M n (j+1) - e ≤ M (n+1) j := by
    have eq : M n (j+1) = ∑ o, d o * p n (X o) * (q j (Y o)-h) := by
      unfold M
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [← stat (p n), ← forward j (p n)]
      congr 1
      simpa only [mul_assoc] using (stat (fun x => p n x * q (j+1) x)).symm
    have bound (o : Ω) :
        d o * p n (X o) * (q j (Y o)-h) ≤
        d o * p n (X o) * (H (Y o) * (q j (Y o)-h)) +
        d o * (1-H (Y o)) * max (q j (Y o)-h) 0 := by
      have le : p n (X o) * (q j (Y o)-h) ≤ max (q j (Y o)-h) 0 :=
        (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hp n (X o)).1).trans
          (mul_le_of_le_one_left (le_max_right _ _) (hp n (X o)).2)
      have u := mul_le_mul_of_nonneg_left le (mul_nonneg (hd o) (sub_nonneg.mpr (hH (Y o))))
      linarith only [u]
    have sum := sum_le_sum (s:=univ) fun o _ => bound o
    rw [sum_add_distrib] at sum
    rw [eq]
    unfold M
    rw [back n (fun x => q j x - h)]
    linarith only [sum, price j hj]
  have main (n j : ℕ) (hn : n+j ≤ r) : -((n:ℝ)+1)*e ≤ M n j := by
    induction n generalizing j with
    | zero => simpa using low j (by omega)
    | succ n ih =>
      push_cast
      linarith only [step n j (by omega), ih (j+1) (by omega)]
  have run (n : ℕ) (hn : n ≤ r) : h^(n+1) - (n:ℝ)^2*e ≤ A n := by
    induction n with
    | zero => simpa [A,hp0] using high.ge
    | succ n ih =>
      have diff : M n 1 = A (n+1) - A n * h := by
        have a := forward 0 (p n)
        have b := back n (fun _ => 1)
        simp only [hq0,zero_add] at a
        simp only [mul_one] at b
        unfold M A
        simp only [mul_sub, sum_sub_distrib, ← sum_mul]
        rw [b, ← a]
        congr 1
        simpa only [mul_assoc] using (stat (fun x => p n x * q 1 x)).symm
      have w := main n 1 hn
      rw [diff] at w
      rw [pow_succ h (n+1)]
      push_cast
      have z := mul_le_mul_of_nonneg_right (ih (by omega)) hh
      have z' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ (n:ℝ)^2 * e by positivity)
      linarith only [w,z,z',show 0 ≤ (n:ℝ)*e by positivity]
  exact run r le_rfl
