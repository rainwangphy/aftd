import AFTD.Prelude
import AFTD.Kb.NumberTheory.DyadicFourthDifferenceOfCorner

/-!
# dyadic_minor_high_differences

Topic: elementary_number_theory   Node: 660493e1e7a3

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Algebra for higher differences on a quadrupling ray. Use the discrete product rule. All interior products vanish at the target precisions even without binomial coefficients. In the square combine both endpoints, since b(i)+b(i+2k) is divisible by sixteen. Induct on the order of the product difference to avoid expanding degree eight.

For sequences a,b,c in a commutative ring take the differences of spacing two at every i+2j, j natural. Assume divisibilities respectively by the triples (4,8,16) for the values, (16,32,128) for the first, (128,256,512) for the second, (512,256,1024) for the fourth and at i alone (512,512,2048) for the eighth differences. At i the fourth and eighth differences of ac−b² are divisible by 4096 and 8192 respectively.
-/

theorem dyadic_minor_high_differences_iter_mul {R : Type} [CommRing R]
    (h : ℕ) (f g : ℕ → R) (n y : ℕ) :
    (fwdDiff h)^[n] (fun x => f x * g x) y =
      ∑ p ∈ Finset.range (n + 1),
        (n.choose p : R) * (fwdDiff h)^[p] f y * (fwdDiff h)^[n - p] g (y + p * h) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [fwdDiff]
      rw [ih (y + h), ih y]
      have hshift : ∀ p : ℕ, (fwdDiff h)^[p] f (y + h) =
          (fwdDiff h)^[p] f y + (fwdDiff h)^[p + 1] f y := by
        intro p
        rw [show p + 1 = Nat.succ p by omega, Function.iterate_succ_apply']
        simp only [fwdDiff]
        ring
      have hidx : ∀ p : ℕ, y + h + p * h = y + (p + 1) * h := by intro p; ring
      simp_rw [hshift, hidx]
      have hmul : ∀ p : ℕ,
          (n.choose p : R) * ((fwdDiff h)^[p] f y + (fwdDiff h)^[p + 1] f y) *
              (fwdDiff h)^[n - p] g (y + (p + 1) * h) =
            (n.choose p : R) * (fwdDiff h)^[p] f y *
                (fwdDiff h)^[n - p] g (y + (p + 1) * h) +
              (n.choose p : R) * (fwdDiff h)^[p + 1] f y *
                (fwdDiff h)^[n - p] g (y + (p + 1) * h) := by intro p; ring
      simp_rw [hmul]
      rw [Finset.sum_add_distrib]
      have hrearr :
          (∑ p ∈ Finset.range (n + 1),
              (n.choose p : R) * (fwdDiff h)^[p] f y *
                (fwdDiff h)^[n - p] g (y + (p + 1) * h) +
            ∑ p ∈ Finset.range (n + 1),
              (n.choose p : R) * (fwdDiff h)^[p + 1] f y *
                (fwdDiff h)^[n - p] g (y + (p + 1) * h)) -
            ∑ p ∈ Finset.range (n + 1),
              (n.choose p : R) * (fwdDiff h)^[p] f y *
                (fwdDiff h)^[n - p] g (y + p * h) =
          ((∑ p ∈ Finset.range (n + 1),
              (n.choose p : R) * (fwdDiff h)^[p] f y *
                (fwdDiff h)^[n - p] g (y + (p + 1) * h)) -
            ∑ p ∈ Finset.range (n + 1),
              (n.choose p : R) * (fwdDiff h)^[p] f y *
                (fwdDiff h)^[n - p] g (y + p * h)) +
            ∑ p ∈ Finset.range (n + 1),
              (n.choose p : R) * (fwdDiff h)^[p + 1] f y *
                (fwdDiff h)^[n - p] g (y + (p + 1) * h) := by abel
      rw [hrearr, ← Finset.sum_sub_distrib]
      have hDg : ∀ (r p : ℕ),
          (fwdDiff h)^[r] g (y + (p + 1) * h) - (fwdDiff h)^[r] g (y + p * h) =
            (fwdDiff h)^[r + 1] g (y + p * h) := by
        intro r p
        have harg : y + (p + 1) * h = (y + p * h) + h := by ring
        rw [harg]
        rw [show r + 1 = Nat.succ r by omega, Function.iterate_succ_apply']
        rfl
      have hUeq :
          (∑ x ∈ Finset.range (n + 1),
              ((n.choose x : R) * (fwdDiff h)^[x] f y *
                (fwdDiff h)^[n - x] g (y + (x + 1) * h) -
              (n.choose x : R) * (fwdDiff h)^[x] f y *
                (fwdDiff h)^[n - x] g (y + x * h))) =
          ∑ p ∈ Finset.range (n + 1),
            (n.choose p : R) * (fwdDiff h)^[p] f y *
              (fwdDiff h)^[n + 1 - p] g (y + p * h) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p < n + 1 := Finset.mem_range.mp hp
        have hsub : n + 1 - p = (n - p) + 1 := by omega
        rw [hsub, ← hDg (n - p) p]
        ring
      rw [hUeq]
      conv_lhs => arg 1; rw [Finset.sum_range_succ']
      conv_lhs => arg 2; rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]; arg 1; rw [Finset.sum_range_succ']
      have hmid :
          (∑ k ∈ Finset.range n,
              (n.choose (k + 1) : R) * (fwdDiff h)^[k + 1] f y *
                (fwdDiff h)^[n + 1 - (k + 1)] g (y + (k + 1) * h)) +
            (∑ k ∈ Finset.range n,
              (n.choose k : R) * (fwdDiff h)^[k + 1] f y *
                (fwdDiff h)^[n - k] g (y + (k + 1) * h)) =
          ∑ k ∈ Finset.range n,
            ((n + 1).choose (k + 1) : R) * (fwdDiff h)^[k + 1] f y *
              (fwdDiff h)^[n + 1 - (k + 1)] g (y + (k + 1) * h) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, Nat.choose_succ_succ]
        norm_num
        ring
      have hu0 :
          (n.choose 0 : R) * (fwdDiff h)^[0] f y *
              (fwdDiff h)^[n + 1 - 0] g (y + 0 * h) =
            ((n + 1).choose 0 : R) * (fwdDiff h)^[0] f y *
              (fwdDiff h)^[n + 1 - 0] g (y + 0 * h) := by simp
      have hvn :
          (n.choose n : R) * (fwdDiff h)^[n + 1] f y *
              (fwdDiff h)^[n - n] g (y + (n + 1) * h) =
            ((n + 1).choose (n + 1) : R) * (fwdDiff h)^[n + 1] f y *
              (fwdDiff h)^[n + 1 - (n + 1)] g (y + (n + 1) * h) := by simp
      rw [← hmid, ← hu0, ← hvn]
      abel

theorem dyadic_minor_high_differences_dvd_pow_mul_mul
    {R : Type} [CommRing R] {k l m t : ℕ} {c x y : R}
    (hc : (2:R)^k ∣ c) (hx : (2:R)^l ∣ x) (hy : (2:R)^m ∣ y)
    (hle : t ≤ k + l + m) : (2:R)^t ∣ c * x * y := by
  have hcl : (2:R)^k * (2:R)^l ∣ c * x := mul_dvd_mul hc hx
  have hclm : ((2:R)^k * (2:R)^l) * (2:R)^m ∣ (c * x) * y := mul_dvd_mul hcl hy
  have hpow : ((2:R)^k * (2:R)^l) * (2:R)^m = (2:R)^(k + l + m) := by rw [← pow_add, ← pow_add]
  rw [hpow] at hclm
  exact (pow_dvd_pow (2:R) hle).trans hclm

theorem dyadic_minor_high_differences_dvd_pow_mul
    {R : Type} [CommRing R] {k l t : ℕ} {x y : R}
    (hx : (2:R)^k ∣ x) (hy : (2:R)^l ∣ y) (hle : t ≤ k + l) :
    (2:R)^t ∣ x * y := by
  have hprod : (2:R)^k * (2:R)^l ∣ x * y := mul_dvd_mul hx hy
  have hpow : (2:R)^k * (2:R)^l = (2:R)^(k + l) := by rw [pow_add]
  rw [hpow] at hprod
  exact (pow_dvd_pow (2:R) hle).trans hprod

theorem dyadic_minor_high_differences_two_pow_dvd_cast_numeral
    {R : Type} [CommRing R] (k n : ℕ) (h : 2 ^ k ∣ n) : (2:R)^k ∣ (n : R) := by
  rcases h with ⟨q, rfl⟩
  refine ⟨(q : R), ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow]
  norm_num

theorem dyadic_minor_high_differences_iter_sub
    {R : Type} [CommRing R] (h : ℕ) (f g : ℕ → R) (n y : ℕ) :
    (fwdDiff h)^[n] (fun x => f x - g x) y =
      (fwdDiff h)^[n] f y - (fwdDiff h)^[n] g y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
      simp only [Function.iterate_succ_apply', fwdDiff]
      rw [ih (y + h), ih y]
      ring

theorem dyadic_minor_high_differences_dvd_iter_of_le
    {R : Type} [CommRing R] (h : ℕ) (d : R) (f : ℕ → R) (i k : ℕ)
    (hf : ∀ j : ℕ, d ∣ (fwdDiff h)^[k] f (i + h * j)) :
    ∀ r : ℕ, k ≤ r → ∀ j : ℕ, d ∣ (fwdDiff h)^[r] f (i + h * j) := by
  have hadd : ∀ n : ℕ, ∀ j : ℕ, d ∣ (fwdDiff h)^[k + n] f (i + h * j) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ n ih =>
        intro j
        rw [show k + (n + 1) = Nat.succ (k + n) by omega, Function.iterate_succ_apply']
        simp only [fwdDiff]
        have hnext := ih (j + 1)
        have hcur := ih j
        have hidx : i + h * j + h = i + h * (j + 1) := by ring
        rw [hidx]
        exact dvd_sub hnext hcur
  intro r hr j
  have h := hadd (r - k) j
  rwa [Nat.add_sub_of_le hr] at h

theorem dyadic_minor_high_differences_dvd_shift_sub
    {R : Type} [CommRing R] (h : ℕ) (d : R) (f : ℕ → R) (i n : ℕ)
    (hf : ∀ j : ℕ, d ∣ fwdDiff h f (i + h * j)) :
    d ∣ f (i + h * n) - f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : f (i + h * (n + 1)) - f i =
          (f (i + h * (n + 1)) - f (i + h * n)) + (f (i + h * n) - f i) := by abel
      rw [hstep]
      apply dvd_add
      · have hidx : i + h * (n + 1) = (i + h * n) + h := by ring
        rw [hidx]
        exact hf n
      · exact ih

theorem dyadic_minor_high_differences {R : Type} [CommRing R] (a b c : ℕ → R) (i : ℕ)
    (h0 : ∀ j : ℕ, (4:R) ∣ a (i+2*j) ∧ (8:R) ∣ b (i+2*j) ∧ (16:R) ∣ c (i+2*j))
    (h1 : ∀ j : ℕ, (16:R) ∣ (fwdDiff (2:ℕ)) a (i+2*j) ∧
      (32:R) ∣ (fwdDiff (2:ℕ)) b (i+2*j) ∧ (128:R) ∣ (fwdDiff (2:ℕ)) c (i+2*j))
    (h2 : ∀ j : ℕ, (128:R) ∣ (fwdDiff (2:ℕ))^[2] a (i+2*j) ∧
      (256:R) ∣ (fwdDiff (2:ℕ))^[2] b (i+2*j) ∧ (512:R) ∣ (fwdDiff (2:ℕ))^[2] c (i+2*j))
    (h4 : ∀ j : ℕ, (512:R) ∣ (fwdDiff (2:ℕ))^[4] a (i+2*j) ∧
      (256:R) ∣ (fwdDiff (2:ℕ))^[4] b (i+2*j) ∧ (1024:R) ∣ (fwdDiff (2:ℕ))^[4] c (i+2*j))
    (h8 : (512:R) ∣ (fwdDiff (2:ℕ))^[8] a i ∧
      (512:R) ∣ (fwdDiff (2:ℕ))^[8] b i ∧ (2048:R) ∣ (fwdDiff (2:ℕ))^[8] c i) :
    let F := fun j => a j*c j-b j^2
    (4096:R) ∣ (fwdDiff (2:ℕ))^[4] F i ∧ (8192:R) ∣ (fwdDiff (2:ℕ))^[8] F i := by
  dsimp only
  have hA0 : ∀ j, (2:R)^2 ∣ a (i + 2*j) := by
    intro j; simpa [show (4:R) = (2:R)^2 by norm_num] using (h0 j).1
  have hB0 : ∀ j, (2:R)^3 ∣ b (i + 2*j) := by
    intro j; simpa [show (8:R) = (2:R)^3 by norm_num] using (h0 j).2.1
  have hC0 : ∀ j, (2:R)^4 ∣ c (i + 2*j) := by
    intro j; simpa [show (16:R) = (2:R)^4 by norm_num] using (h0 j).2.2
  have hA1 : ∀ j, (2:R)^4 ∣ (fwdDiff (2:ℕ)) a (i + 2*j) := by
    intro j; simpa [show (16:R) = (2:R)^4 by norm_num] using (h1 j).1
  have hB1 : ∀ j, (2:R)^5 ∣ (fwdDiff (2:ℕ)) b (i + 2*j) := by
    intro j; simpa [show (32:R) = (2:R)^5 by norm_num] using (h1 j).2.1
  have hC1 : ∀ j, (2:R)^7 ∣ (fwdDiff (2:ℕ)) c (i + 2*j) := by
    intro j; simpa [show (128:R) = (2:R)^7 by norm_num] using (h1 j).2.2
  have hA2 : ∀ j, (2:R)^7 ∣ (fwdDiff (2:ℕ))^[2] a (i + 2*j) := by
    intro j; simpa [show (128:R) = (2:R)^7 by norm_num] using (h2 j).1
  have hB2 : ∀ j, (2:R)^8 ∣ (fwdDiff (2:ℕ))^[2] b (i + 2*j) := by
    intro j; simpa [show (256:R) = (2:R)^8 by norm_num] using (h2 j).2.1
  have hC2 : ∀ j, (2:R)^9 ∣ (fwdDiff (2:ℕ))^[2] c (i + 2*j) := by
    intro j; simpa [show (512:R) = (2:R)^9 by norm_num] using (h2 j).2.2
  have hA4 : ∀ j, (2:R)^9 ∣ (fwdDiff (2:ℕ))^[4] a (i + 2*j) := by
    intro j; simpa [show (512:R) = (2:R)^9 by norm_num] using (h4 j).1
  have hC4 : ∀ j, (2:R)^10 ∣ (fwdDiff (2:ℕ))^[4] c (i + 2*j) := by
    intro j; simpa [show (1024:R) = (2:R)^10 by norm_num] using (h4 j).2.2
  have hA8i : (2:R)^9 ∣ (fwdDiff (2:ℕ))^[8] a i := by
    simpa [show (512:R) = (2:R)^9 by norm_num] using h8.1
  have hB8i : (2:R)^9 ∣ (fwdDiff (2:ℕ))^[8] b i := by
    simpa [show (512:R) = (2:R)^9 by norm_num] using h8.2.1
  have hC8i : (2:R)^11 ∣ (fwdDiff (2:ℕ))^[8] c i := by
    simpa [show (2048:R) = (2:R)^11 by norm_num] using h8.2.2
  have hA2ge := dyadic_minor_high_differences_dvd_iter_of_le (2:ℕ) ((2:R)^7) a i 2 hA2
  have hA4ge := dyadic_minor_high_differences_dvd_iter_of_le (2:ℕ) ((2:R)^9) a i 4 hA4
  have hB2ge := dyadic_minor_high_differences_dvd_iter_of_le (2:ℕ) ((2:R)^8) b i 2 hB2
  have hC2ge := dyadic_minor_high_differences_dvd_iter_of_le (2:ℕ) ((2:R)^9) c i 2 hC2
  have hC4ge := dyadic_minor_high_differences_dvd_iter_of_le (2:ℕ) ((2:R)^10) c i 4 hC4
  have hBdiff4 : (2:R)^5 ∣ b (i + 8) - b i := by
    simpa using dyadic_minor_high_differences_dvd_shift_sub (2:ℕ) ((2:R)^5) b i 4 hB1
  have hBdiff8 : (2:R)^5 ∣ b (i + 16) - b i := by
    simpa using dyadic_minor_high_differences_dvd_shift_sub (2:ℕ) ((2:R)^5) b i 8 hB1
  have hAC4 : (2:R)^12 ∣ (fwdDiff (2:ℕ))^[4] (fun x => a x * c x) i := by
    rw [dyadic_minor_high_differences_iter_mul (2:ℕ) a c 4 i]
    apply Finset.dvd_sum
    intro p hp
    rw [Finset.mem_range] at hp
    interval_cases p
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=0) (l:=2) (m:=10) (t:=12) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA0 0
      · simpa using hC4ge 4 (by norm_num) 0
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=4) (m:=9) (t:=12) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA1 0
      · simpa using hC2ge 3 (by norm_num) 1
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=1) (l:=7) (m:=9) (t:=12) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA2ge 2 (by norm_num) 0
      · simpa using hC2ge 2 (by norm_num) 2
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=7) (m:=7) (t:=12) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA2ge 3 (by norm_num) 0
      · simpa using hC1 3
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=0) (l:=9) (m:=4) (t:=12) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA4ge 4 (by norm_num) 0
      · simpa using hC0 4
  have hAC8 : (2:R)^13 ∣ (fwdDiff (2:ℕ))^[8] (fun x => a x * c x) i := by
    rw [dyadic_minor_high_differences_iter_mul (2:ℕ) a c 8 i]
    apply Finset.dvd_sum
    intro p hp
    rw [Finset.mem_range] at hp
    interval_cases p
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=0) (l:=2) (m:=11) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA0 0
      · simpa using hC8i
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=4) (m:=10) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA1 0
      · simpa using hC4ge 7 (by norm_num) 1
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=7) (m:=10) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA2ge 2 (by norm_num) 0
      · simpa using hC4ge 6 (by norm_num) 2
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=7) (m:=10) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA2ge 3 (by norm_num) 0
      · simpa using hC4ge 5 (by norm_num) 3
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=1) (l:=9) (m:=10) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA4ge 4 (by norm_num) 0
      · simpa using hC4ge 4 (by norm_num) 4
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=9) (m:=9) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA4ge 5 (by norm_num) 0
      · simpa using hC2ge 3 (by norm_num) 5
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=9) (m:=9) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA4ge 6 (by norm_num) 0
      · simpa using hC2ge 2 (by norm_num) 6
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=9) (m:=7) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA4ge 7 (by norm_num) 0
      · simpa using hC1 7
    · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=0) (l:=9) (m:=4) (t:=13) ?_ ?_ ?_ (by norm_num)
      · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
      · simpa using hA8i
      · simpa using hC0 8
  have hBC4 : (2:R)^12 ∣ (fwdDiff (2:ℕ))^[4] (fun x => b x * b x) i := by
    rw [dyadic_minor_high_differences_iter_mul (2:ℕ) b b 4 i]
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ']
    rw [add_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro k hk
      rw [Finset.mem_range] at hk
      interval_cases k
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=5) (m:=8) (t:=12) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB1 0
        · simpa using hB2ge 3 (by norm_num) 1
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=1) (l:=8) (m:=8) (t:=12) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 2 (by norm_num) 0
        · simpa using hB2ge 2 (by norm_num) 2
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=8) (m:=5) (t:=12) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 3 (by norm_num) 0
        · simpa using hB1 3
    · have hpart1 : (2:R)^12 ∣ (2:R) * b i * (fwdDiff (2:ℕ))^[4] b i := by
        refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=1) (l:=3) (m:=8) (t:=12) ?_ ?_ ?_ (by norm_num)
        · simp
        · simpa using hB0 0
        · simpa using hB2ge 4 (by norm_num) 0
      have hpart2 : (2:R)^12 ∣ (fwdDiff (2:ℕ))^[4] b i * (b (i + 8) - b i) := by
        refine dyadic_minor_high_differences_dvd_pow_mul (k:=8) (l:=5) (t:=12) ?_ ?_ (by norm_num)
        · simpa using hB2ge 4 (by norm_num) 0
        · exact hBdiff4
      have hsum := dvd_add hpart1 hpart2
      have heq :
          (Nat.choose 4 0 : R) * (fwdDiff (2:ℕ))^[0] b i *
              (fwdDiff (2:ℕ))^[4 - 0] b (i + 0 * 2) +
            (Nat.choose 4 4 : R) * (fwdDiff (2:ℕ))^[4] b i *
              (fwdDiff (2:ℕ))^[4 - 4] b (i + 4 * 2) =
          (2:R) * b i * (fwdDiff (2:ℕ))^[4] b i +
            (fwdDiff (2:ℕ))^[4] b i * (b (i + 8) - b i) := by
        simp [Nat.choose]
        ring
      rw [heq]
      exact hsum
  have hBC8 : (2:R)^13 ∣ (fwdDiff (2:ℕ))^[8] (fun x => b x * b x) i := by
    rw [dyadic_minor_high_differences_iter_mul (2:ℕ) b b 8 i]
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ']
    rw [add_assoc]
    apply dvd_add
    · apply Finset.dvd_sum
      intro k hk
      rw [Finset.mem_range] at hk
      interval_cases k
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=5) (m:=8) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB1 0
        · simpa using hB2ge 7 (by norm_num) 1
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=8) (m:=8) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 2 (by norm_num) 0
        · simpa using hB2ge 6 (by norm_num) 2
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=8) (m:=8) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 3 (by norm_num) 0
        · simpa using hB2ge 5 (by norm_num) 3
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=1) (l:=8) (m:=8) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 4 (by norm_num) 0
        · simpa using hB2ge 4 (by norm_num) 4
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=8) (m:=8) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 5 (by norm_num) 0
        · simpa using hB2ge 3 (by norm_num) 5
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=2) (l:=8) (m:=8) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 6 (by norm_num) 0
        · simpa using hB2ge 2 (by norm_num) 6
      · refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=3) (l:=8) (m:=5) (t:=13) ?_ ?_ ?_ (by norm_num)
        · apply dyadic_minor_high_differences_two_pow_dvd_cast_numeral; norm_num [Nat.choose]
        · simpa using hB2ge 7 (by norm_num) 0
        · simpa using hB1 7
    · have hpart1 : (2:R)^13 ∣ (2:R) * b i * (fwdDiff (2:ℕ))^[8] b i := by
        refine dyadic_minor_high_differences_dvd_pow_mul_mul (k:=1) (l:=3) (m:=9) (t:=13) ?_ ?_ ?_ (by norm_num)
        · simp
        · simpa using hB0 0
        · simpa using hB8i
      have hpart2 : (2:R)^13 ∣ (fwdDiff (2:ℕ))^[8] b i * (b (i + 16) - b i) := by
        refine dyadic_minor_high_differences_dvd_pow_mul (k:=9) (l:=5) (t:=13) ?_ ?_ (by norm_num)
        · simpa using hB8i
        · exact hBdiff8
      have hsum := dvd_add hpart1 hpart2
      have heq :
          (Nat.choose 8 0 : R) * (fwdDiff (2:ℕ))^[0] b i *
              (fwdDiff (2:ℕ))^[8 - 0] b (i + 0 * 2) +
            (Nat.choose 8 8 : R) * (fwdDiff (2:ℕ))^[8] b i *
              (fwdDiff (2:ℕ))^[8 - 8] b (i + 8 * 2) =
          (2:R) * b i * (fwdDiff (2:ℕ))^[8] b i +
            (fwdDiff (2:ℕ))^[8] b i * (b (i + 16) - b i) := by
        simp [Nat.choose]
        ring
      rw [heq]
      exact hsum
  have hF4 : (2:R)^12 ∣ (fwdDiff (2:ℕ))^[4] (fun j => a j * c j - b j ^ 2) i := by
    have hfun : (fun j => a j * c j - b j ^ 2) =
        (fun j => a j * c j - b j * b j) := by
      funext j; rw [pow_two]
    rw [hfun, dyadic_minor_high_differences_iter_sub (2:ℕ) (fun j => a j * c j)
      (fun j => b j * b j) 4 i]
    exact dvd_sub hAC4 hBC4
  have hF8 : (2:R)^13 ∣ (fwdDiff (2:ℕ))^[8] (fun j => a j * c j - b j ^ 2) i := by
    have hfun : (fun j => a j * c j - b j ^ 2) =
        (fun j => a j * c j - b j * b j) := by
      funext j; rw [pow_two]
    rw [hfun, dyadic_minor_high_differences_iter_sub (2:ℕ) (fun j => a j * c j)
      (fun j => b j * b j) 8 i]
    exact dvd_sub hAC8 hBC8
  constructor
  · simpa [show (4096:R) = (2:R)^12 by norm_num] using hF4
  · simpa [show (8192:R) = (2:R)^13 by norm_num] using hF8
