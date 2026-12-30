import AFTD.Prelude
import AFTD.Kb.Tcs.BrgcTentPeakSymmetry
import AFTD.Kb.Tcs.BrgcTentPeakPair
import AFTD.Kb.Tcs.BrgcWordOneBitIffRankReflection
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankModFour
import AFTD.Kb.Tcs.BitwordIsRotation
import AFTD.Kb.Tcs.BrgcNecklaceFirstRank
import AFTD.Kb.Tcs.BrgcWord

/-!
# brgc_consecutive_first_rank_word_one_bit

Topic: combinatorics   Node: 86325fd8d365

Provenance: helper lemma. step towards brgc_necklace_order_consecutive_adjacent_of_prime

For prime n, consecutive first-occurrence ranks t < t' of nonconstant necklaces of length n encode words that differ in exactly one bit, with no rotation needed: brgc_word t xor brgc_word t' is a single power of two below 2^n.
-/

namespace BrgcPeak

lemma xor_box {a b r k : ℕ} (ha : r * 2^k ≤ a) (hb : r * 2^k ≤ b)
    (hs : a+b+1 = (2*r+1)*2^k) : a ^^^ b = 2^k-1 := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero, mul_one] at ha hb hs
    have eq : a = b := by omega
    simp [eq]
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc] at ha hb hs
    have hbit : (a ^^^ b) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    have hd : (a ^^^ b) / 2 = 2^k-1 := by
      rw [Nat.xor_div_two]
      exact ih (by omega) (by omega) (by omega)
    have := Nat.two_pow_pos k
    rw [pow_succ]
    omega

theorem peak_xor {n m i h j : ℕ} {P Q c : ℝ} (hm : 1 < m) (hmn : m < n)
    (hp : P = (2:ℝ)^n - ((2*h+1 : ℕ) : ℝ))
    (hq : Q = (2:ℝ)^n - ((2*i+1 : ℕ) : ℝ))
    (hc : c = ((2*j+1 : ℕ) : ℝ)*2^(n-m))
    (hlo : 0 < c-P) (hhi : c-P < 2^(n-m)) (hs : P+Q = 2*c) :
    (4*i+2) ^^^ (4*h+1) = 2^(n-m+2)-1 := by
  push_cast at hp hq hc
  have hih : i < h := by
    have f : (i:ℝ) < (h:ℝ) := by linarith only [hp,hq,hlo,hs]
    exact_mod_cast f
  have hsmall : h < i+2^(n-m) := by
    have f : (h:ℝ) < (i:ℝ)+2^(n-m) := by linarith only [hp,hq,hhi,hs]
    exact_mod_cast f
  have hsum : i+h+1+(2*j+1)*2^(n-m) = 2^n := by
    have f : (i:ℝ)+h+1+(2*j+1)*2^(n-m) = 2^n := by
      linarith only [hp,hq,hc,hs]
    exact_mod_cast f
  have hpow : (2:ℕ)^m*2^(n-m) = 2^n := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  rw [← hpow] at hsum
  have hj : 2*j+1 < 2^m := by
    by_contra! g
    have hh := Nat.mul_le_mul_right (2^(n-m)) g
    omega
  have heven : (2:ℕ)^m % 2 = 0 := by
    cases m with
    | zero => omega
    | succ k => rw [pow_succ]; omega
  obtain ⟨r,hr⟩ : ∃ r : ℕ, (2*r+1)+(2*j+1)=2^m := ⟨2^m/2-j-1,by omega⟩
  rw [← hr, Nat.add_mul (2*r+1) (2*j+1) (2^(n-m))] at hsum
  have he : i+h+1 = (2*r+1)*2^(n-m) := Nat.add_right_cancel hsum
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at he
  apply xor_box (r := r)
  · rw [pow_add, ← Nat.mul_assoc]
    norm_num
    omega
  · rw [pow_add, ← Nat.mul_assoc]
    norm_num
    omega
  · rw [pow_add, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 r]
    norm_num
    omega

end BrgcPeak

namespace BrgcPeak

lemma gap_of_ranks {n i h : ℕ} (hp : n.Prime) (hn : 3 ≤ n) (hh : 4*h+1 < 2^n)
    (between : ∀ s, 4*i+2 < s → s < 4*h+1 → ¬ brgc_necklace_first_rank n s)
    (x : ℝ) (px : (2:ℝ)^n - ↑(2*h+1 : ℕ) < x) (xq : x < (2:ℝ)^n - ↑(2*i+1 : ℕ)) :
    ¬ Peak (2^n) n x := by
  intro hx
  obtain ⟨j,hj,hxj⟩ := (lattice (by omega : 0 < n)).mp hx.2.2.1
  have pow := twice hp.two_le
  obtain ⟨l,hl⟩ : ∃ l : ℕ, (2*j+1)+(2*l+1) = (2:ℕ)^n :=
    ⟨2^(n-1)-j-1,by omega⟩
  have ex : x = (2:ℝ)^n - ↑(2*l+1 : ℕ) := by
    rw [hxj,eq_sub_iff_add_eq]
    exact_mod_cast hl
  rw [ex] at px xq hx
  push_cast at px xq
  have il : i < l := by
    have h' : (i:ℝ) < (l:ℝ) := by linarith only [xq]
    exact_mod_cast h'
  have lh : l < h := by
    have h' : (l:ℝ) < (h:ℝ) := by linarith only [px]
    exact_mod_cast h'
  exact between (4*l+1) (by omega) (by omega) (paired hp hn (by omega) hx).1

lemma separate_pairs {n i h : ℕ} (hp : n.Prime) (hn : 3 ≤ n)
    (_hi : 4*i+1 < 2^n) (hh : 4*h+1 < 2^n) (ih : i < h)
    (p : Peak (2^n) n ((2:ℝ)^n - ↑(2*h+1 : ℕ)))
    (q : Peak (2^n) n ((2:ℝ)^n - ↑(2*i+1 : ℕ)))
    (between : ∀ s, 4*i+2 < s → s < 4*h+1 → ¬ brgc_necklace_first_rank n s) :
    ∃ k < n, (4*i+2) ^^^ (4*h+1) = 2^(k+1)-1 := by
  let P := (2:ℝ)^n - ↑(2*h+1 : ℕ)
  let Q := (2:ℝ)^n - ↑(2*i+1 : ℕ)
  have hP : (2:ℝ)^n < 2*P := by
    have a : 3*(2:ℝ)^n < 4*P := peak_high hn p
    linarith only [a,show (0:ℝ) < 2^n by positivity]
  have pq : P < Q := by
    unfold P Q
    push_cast
    linarith only [show (i:ℝ) < (h:ℝ) by exact_mod_cast ih]
  obtain ⟨m,j,hm,hmn,c,hc,pc,cq,fold,early⟩ := box hp.two_le p q hP pq
  have nd : ¬m ∣ n := by
    intro d
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  have hs := brgc_tent_peak_symmetry p q pc cq (by omega) hmn nd fold early (gap_of_ranks hp hn hh between)
  have hhi : c-P < 2^(n-m) := by
    have g := p.pos_iter hmn
    rw [fold _ le_rfl pq.le, abs_of_neg (sub_neg.mpr pc)] at g
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^m)).mp
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
    change 0 < (2:ℝ)^n - 2^m * -(P-c) at g
    linarith only [g]
  refine ⟨n-m+1,by omega,?_⟩
  exact peak_xor (i := i) (h := h) (P := P) (Q := Q) hm hmn rfl rfl hc (sub_pos.mpr pc) hhi hs

theorem rank_reflection {n t u : ℕ} (hp : n.Prime)
    (ht : brgc_necklace_first_rank n t) (hu : brgc_necklace_first_rank n u) (tu : t < u)
    (between : ∀ s, t < s → s < u → ¬ brgc_necklace_first_rank n s) :
    ∃ k < n, t ^^^ u = 2^(k+1)-1 := by
  have p2 := hp.two_le
  have lt := ht.1
  have lu := hu.1
  have rt := brgc_necklace_first_rank_mod_four p2 ht
  have ru := brgc_necklace_first_rank_mod_four p2 hu
  obtain ⟨i,ti⟩ : ∃ i : ℕ, t = 4*i+1 ∨ t = 4*i+2 := ⟨t/4,by omega⟩
  obtain ⟨h,uh⟩ : ∃ h : ℕ, u = 4*h+1 ∨ u = 4*h+2 := ⟨u/4,by omega⟩
  by_cases eq : i = h
  · refine ⟨1,by omega,?_⟩
    apply xor_box (r := i) <;> norm_num <;> omega
  have ih : i < h := by omega
  have hn : 3 ≤ n := by
    by_contra! low
    have e : n = 2 := by omega
    rw [e] at lu
    norm_num at lu
    omega
  have hi : 4*i+1 < 2^n := by omega
  have hh : 4*h+1 < 2^n := by omega
  have q := (bridge hp hn hi).mp (by
    rcases ti with e|e
    · left; rwa [←e]
    · right; rwa [←e])
  have p := (bridge hp hn hh).mp (by
    rcases uh with e|e
    · left; rwa [←e]
    · right; rwa [←e])
  have et : t = 4*i+2 := by
    refine ti.resolve_left ?_
    intro e
    exact between (4*i+2) (by omega) (by omega) (paired hp hn hi q).2
  have eu : u = 4*h+1 := by
    refine uh.resolve_right ?_
    intro e
    exact between (4*h+1) (by omega) (by omega) (paired hp hn hh p).1
  rw [et,eu] at between ⊢
  exact separate_pairs hp hn hi hh ih p q between

end BrgcPeak

/-- The prime case of the Degni–Drisko conjecture in its original one-bit form (rotation zero, not just adjacency). -/
theorem brgc_consecutive_first_rank_word_one_bit :
    ∀ n : ℕ, n.Prime → ∀ t t' : ℕ, brgc_necklace_first_rank n t →
      brgc_necklace_first_rank n t' → t < t' →
      (∀ s, t < s → s < t' → ¬ brgc_necklace_first_rank n s) →
      ∃ k, k < n ∧ brgc_word t ^^^ brgc_word t' = 2 ^ k := by
  intro n hp t u ht hu tu between
  obtain ⟨k,hk,e⟩ := BrgcPeak.rank_reflection hp ht hu tu between
  exact ⟨k,hk,(brgc_word_one_bit_iff_rank_reflection t u k).mpr e⟩
