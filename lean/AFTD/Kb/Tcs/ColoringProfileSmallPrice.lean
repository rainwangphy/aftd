import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileCorePerturbation
import AFTD.Kb.Tcs.ColoringProfileLongScalar

/-!
# coloring_profile_small_price

Topic: information   Node: 19bc735230bc

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For t≥4, reals 0<s≤1, M>0 and h satisfying 256t²M≤1, h≤s^t and h+8M≤(s+8M)^t, there exists d>0 such that h/(s^(t−1)(s+M))+dM<1 and 1/s^b≤db for every natural 2≤b<t.
-/

theorem coloring_profile_small_price (t : ℕ) (ht : 4 ≤ t) (s M h : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1) (hM : 0 < M)
    (htiny : 256*(t : ℝ)^2*M ≤ 1)
    (hcore : h ≤ s^t) (hstep : h+8*M ≤ (s+8*M)^t) :
    let D := s^(t-1)*(s+M)
    ∃ d : ℝ, 0 < d ∧ h/D+d*M < 1 ∧
      ∀ b : ℕ, 2 ≤ b → b < t → 1/s^b ≤ d*b := by
  intro D
  cases t with
  | zero => omega
  | succ n =>
    have hn : 3 ≤ n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.cast_succ] at htiny
    have hh := coloring_profile_core_perturbation n hn s M h hs hs' hM htiny hcore hstep
    have hD : D = s^n*(s+M) := rfl
    have hD0 : 0 < D := by rw [hD]; positivity
    let L := max (1/(2*s^2)) (1/((n : ℝ)*s^n))
    have hL : 0 < L := lt_of_lt_of_le (by positivity : 0 < 1/(2*s^2)) (le_max_left ..)
    have hgap : L < (1-h/D)/M := by
      have he : D*L = max (s^(n-2)*(s+M)/2) ((s+M)/n) := by
        unfold L
        rw [mul_max_of_nonneg _ _ hD0.le,hD]
        congr 1
        · rw [show s^n = s^(n-2)*s^2 by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
          field_simp
        · field_simp
      rw [← he,← hD,lt_div_iff₀ hM] at hh
      rw [lt_div_iff₀ hM,lt_sub_iff_add_lt]
      apply lt_of_mul_lt_mul_left _ hD0.le
      rw [mul_add,mul_div_cancel₀ _ hD0.ne']
      linarith only [hh]
    obtain ⟨d,hd,hcost⟩ := exists_between hgap
    have hd0 := hL.trans hd
    refine ⟨d,hd0,by linarith only [(lt_div_iff₀ hM).mp hcost],?_⟩
    intro b hb hbt
    have hl := (lt_of_le_of_lt (le_max_left _ _) hd)
    have hr := (lt_of_le_of_lt (le_max_right _ _) hd)
    have h1 : 1/d < 2*s^2 := by
      exact (div_lt_iff₀ hd0).mpr (by
        rw [mul_comm]
        exact (div_lt_iff₀ (by positivity)).mp hl)
    have h2 : 1/d < (n : ℝ)*s^n := by
      exact (div_lt_iff₀ hd0).mpr (by
        rw [mul_comm]
        exact (div_lt_iff₀ (by positivity)).mp hr)
    have h3 : 1/d ≤ (b : ℝ)*s^b := by
      rcases (show b ≤ n by omega).eq_or_lt with he|he
      · subst b; exact h2.le
      have heq : (n : ℝ)*(1/d/n) = 1/d := mul_div_cancel₀ _ hn'.ne'
      have h := coloring_profile_long_scalar n 2 b (by decide) hb he s 1 (1/d/n)
        hs zero_lt_one (by positivity) (by rw [heq,one_pow,mul_one]; simpa only [Nat.cast_ofNat] using h1)
        ((div_le_iff₀ hn').mpr (by rw [mul_comm]; exact h2.le))
      rw [heq,one_pow,mul_one] at h
      exact h.le
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hd0).mp h3]
