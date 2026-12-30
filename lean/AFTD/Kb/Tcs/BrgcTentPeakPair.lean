import AFTD.Prelude
import AFTD.Kb.Tcs.BrgcTentPeakSymmetry
import AFTD.Kb.Tcs.BrgcInverseRotateTentFormula
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankModFour
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankRotationMax
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankExistsOfNonconstant
import AFTD.Kb.Tcs.BrgcInverseFlipPreservesRotationMax
import AFTD.Kb.Tcs.BrgcWordEqZeroIff
import AFTD.Kb.Tcs.BitwordIsAperiodicOfPrime
import AFTD.Kb.Tcs.BrgcWordInverse
import AFTD.Kb.Tcs.BitwordRotateIterateSelf
import AFTD.Kb.Tcs.BrgcWordXor
import AFTD.Kb.Tcs.BrgcInverseWord
import AFTD.Kb.Tcs.BrgcWordLtTwoPow
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankMinRotations
import AFTD.Kb.Tcs.BrgcNecklaceFirstRankWordOdd
import AFTD.Kb.Tcs.BitwordIsRotation
import AFTD.Kb.Tcs.BitwordRotate
import AFTD.Kb.Tcs.BrgcInverse
import AFTD.Kb.Tcs.BitwordIsAperiodic
import AFTD.Kb.Tcs.BrgcNecklaceFirstRank
import AFTD.Kb.Tcs.BrgcWord

/-!
# brgc_tent_peak_pair

Topic: combinatorics   Node: bb32fcce2e91

Provenance: helper lemma. OP-392, arXiv:2610.24758, Conjecture 1. Original tent map argument, with its proof guide in state/campaigns/brgc_necklace_order_consecutive_adjacent_of_prime.

Let n be an odd prime and 4i+1 < 2^n. Both ranks 4i+1 and 4i+2 are first occurrences of nonconstant necklaces if and only if 2^n−(2i+1) is a peak of depth n for the tent map at height 2^n. Either rank alone implies both.
-/

namespace BrgcPeak

lemma box_scale_one (a N x : ℝ) (ha : 0 ≤ a) :
    T (a * N) (a * x) = a * T N x := by
  unfold T
  rw [mul_min_of_nonneg _ _ ha]
  congr 1 <;> ring

lemma box_scale (a N x : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (T (a * N))^[k] (a * x) = a * (T N)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, box_scale_one _ _ _ ha]

lemma box_hit (N x : ℝ) : T N x = N ↔ 2*x = N := by
  unfold T
  rcases le_total (2*x) (2*(N-x)) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    constructor <;> intro <;> linarith

lemma box_symm (B : ℕ) (x : ℝ) :
    (∃ i : ℕ, 2*i+1 < 2*B ∧ 2*(B:ℝ)-x = ((2*i+1:ℕ) : ℝ)) ↔
    (∃ i : ℕ, 2*i+1 < 2*B ∧ x = ((2*i+1:ℕ) : ℝ)) := by
  have f (i : ℕ) (h : 2*i+1 < 2*B) :
      ∃ j : ℕ, 2*j+1 < 2*B ∧ ((2*i+1:ℕ) : ℝ) + ((2*j+1:ℕ) : ℝ) = 2*(B:ℝ) := by
    refine ⟨B-i-1, by omega, ?_⟩
    exact_mod_cast (show (2*i+1) + (2*(B-i-1)+1) = 2*B by omega)
  constructor
  · rintro ⟨i,h,e⟩
    obtain ⟨j,hj,k⟩ := f i h
    exact ⟨j,hj,by linarith only [e,k]⟩
  · rintro ⟨i,h,e⟩
    obtain ⟨j,hj,k⟩ := f i h
    exact ⟨j,hj,by linarith only [e,k]⟩

lemma box_fold (B : ℕ) (hB : B % 2 = 0) (x : ℝ) :
    (∃ i : ℕ, 2*i+1 < B ∧ min x (2*(B:ℝ)-x) = ((2*i+1:ℕ) : ℝ)) ↔
    (∃ i : ℕ, 2*i+1 < 2*B ∧ x = ((2*i+1:ℕ) : ℝ)) := by
  have f (y : ℝ) (hy : y ≤ (B:ℝ)) :
      (∃ i : ℕ, 2*i+1 < B ∧ y = ((2*i+1:ℕ) : ℝ)) ↔
      (∃ i : ℕ, 2*i+1 < 2*B ∧ y = ((2*i+1:ℕ) : ℝ)) := by
    constructor
    · rintro ⟨i,h,e⟩
      exact ⟨i, by omega, e⟩
    · rintro ⟨i,_,e⟩
      rw [e] at hy
      have h : 2*i+1 ≤ B := by exact_mod_cast hy
      exact ⟨i, by omega, e⟩
  rcases le_total x (2*(B:ℝ)-x) with h|h
  · rw [min_eq_left h]
    exact f _ (by linarith)
  · rw [min_eq_right h]
    exact (f (2*(B:ℝ)-x) (by linarith)).trans (box_symm B x)

theorem lattice {n : ℕ} {x : ℝ} (hn : 0 < n) :
    (T (2^n))^[n] x = (2:ℝ)^n ↔ ∃ i : ℕ, 2*i+1 < 2^n ∧ x = (↑(2*i+1 : ℕ) : ℝ) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      simp only [Nat.zero_add, Function.iterate_one, pow_one, box_hit]
      constructor
      · intro h
        refine ⟨0, by decide, ?_⟩
        norm_num
        linarith
      · rintro ⟨i,hi,rfl⟩
        have : i = 0 := by omega
        norm_num [this]
    have hfold : T (2^(n+1)) x = 2 * min x (2 * (2:ℝ)^n - x) := by
      unfold T
      rw [pow_succ', mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    rw [Function.iterate_succ_apply, hfold, pow_succ',
      box_scale 2 _ _ (by norm_num), mul_right_inj' (by norm_num : (2:ℝ) ≠ 0), ih (by omega)]
    have hB : (2:ℕ)^n % 2 = 0 := by
      cases n with
      | zero => contradiction
      | succ t => rw [pow_succ]; omega
    rw [pow_succ' (2:ℕ)]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using box_fold (2^n) hB x

lemma box_center {n m : ℕ} {c : ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (hit : (T (2^n))^[m] c = (2:ℝ)^n) :
    ∃ i : ℕ, c = ((↑(2*i+1 : ℕ) : ℝ) * 2^(n-m)) := by
  let a : ℝ := 2^(n-m)
  have ha : 0 < a := by unfold a; positivity
  have e : a * 2^m = (2:ℝ)^n := by
    unfold a
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have he : a * (c / a) = c := mul_div_cancel₀ c ha.ne'
  have hid := box_scale a (2^m) (c/a) ha.le m
  rw [e,he,hit,← e] at hid
  have hh := (mul_left_cancel₀ ha.ne' hid.symm)
  obtain ⟨i,_,hi⟩ := (lattice hm).mp hh
  exact ⟨i,(div_eq_iff ha.ne').mp hi⟩

end BrgcPeak

namespace BrgcPeak

lemma box_side {N P Q : ℝ} (i : ℕ)
    (avoid : ∀ x ∈ Set.Icc P Q, (T N)^[i+1] x ≠ N) :
    (∀ x ∈ Set.Icc P Q, (T N)^[i+1] x = 2 * (T N)^[i] x) ∨
    (∀ x ∈ Set.Icc P Q, (T N)^[i+1] x = 2 * (N - (T N)^[i] x)) := by
  have hc : Continuous (T N) := by unfold T; fun_prop
  have h (z : ℝ) (hz : z ∈ Set.Icc P Q) (e : (T N)^[i] z = N / 2) : False := by
    apply avoid z hz
    rw [Function.iterate_succ_apply', box_hit, e]
    ring
  rcases le_total ((T N)^[i] P) (N/2) with hp|hp
  · left
    intro x hx
    have hle : (T N)^[i] x ≤ N/2 := by
      by_contra! hgt
      obtain ⟨z,⟨hz,hzx⟩,e⟩ := intermediate_value_Icc hx.1 (hc.iterate i).continuousOn
        (show N/2 ∈ Set.Icc ((T N)^[i] P) ((T N)^[i] x) from ⟨hp,hgt.le⟩)
      exact h z ⟨hz,hzx.trans hx.2⟩ e
    rw [Function.iterate_succ_apply', T, min_eq_left (by linarith)]
  · right
    intro x hx
    have hle : N/2 ≤ (T N)^[i] x := by
      by_contra! hgt
      obtain ⟨z,⟨hz,hzx⟩,e⟩ := intermediate_value_Icc' hx.1 (hc.iterate i).continuousOn
        (show N/2 ∈ Set.Icc ((T N)^[i] x) ((T N)^[i] P) from ⟨hgt.le,hp⟩)
      exact h z ⟨hz,hzx.trans hx.2⟩ e
    rw [Function.iterate_succ_apply', T, min_eq_right (by linarith)]

lemma box_slope {N P Q : ℝ} (j : ℕ)
    (avoid : ∀ i < j, ∀ x ∈ Set.Icc P Q, (T N)^[i+1] x ≠ N) :
    ∃ s : ℝ, (s = 2^j ∨ s = -(2^j)) ∧
      ∀ x ∈ Set.Icc P Q, ∀ y ∈ Set.Icc P Q, (T N)^[j] x - (T N)^[j] y = s * (x-y) := by
  induction j with
  | zero =>
    refine ⟨1, Or.inl (by norm_num), ?_⟩
    intro x _ y _
    simp
  | succ j ih =>
    obtain ⟨s,hs,line⟩ := ih (fun i hi => avoid i (by omega))
    rcases box_side j (avoid j (by omega)) with step|step
    · refine ⟨2*s, ?_, ?_⟩
      · rw [pow_succ']
        rcases hs with hs|hs
        · left; rw [hs]
        · right; rw [hs]; ring
      · intro x hx y hy
        rw [step x hx, step y hy]
        linarith only [line x hx y hy]
    · refine ⟨-(2*s), ?_, ?_⟩
      · rw [pow_succ']
        rcases hs with hs|hs
        · right; rw [hs]
        · left; rw [hs]; ring
      · intro x hx y hy
        rw [step x hx, step y hy]
        linarith only [line x hx y hy]

lemma box_early {N P Q : ℝ} {j : ℕ} (pq : P ≤ Q)
    (avoid : ∀ i < j, ∀ x ∈ Set.Icc P Q, (T N)^[i+1] x ≠ N)
    (p : (T N)^[j] P < P) (q : (T N)^[j] Q < Q)
    (x : ℝ) (hx : x ∈ Set.Icc P Q) : (T N)^[j] x < x := by
  obtain ⟨s,hs,line⟩ := box_slope j avoid
  rcases hs with rfl|rfl
  · have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have h' := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)
    linarith only [q,h',line Q ⟨pq,le_rfl⟩ x hx]
  · have h := mul_nonneg (show (0:ℝ) ≤ 2^j by positivity) (sub_nonneg.mpr hx.1)
    linarith only [p,h,hx.1,line x hx P ⟨le_rfl,pq⟩]

lemma box_abs (N x : ℝ) : T N x = N - |2*x-N| := by
  unfold T
  rcases le_total (2*x) N with h|h
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
    ring

lemma box_formula {N P Q c : ℝ} {j : ℕ}
    (avoid : ∀ i < j, ∀ x ∈ Set.Icc P Q, (T N)^[i+1] x ≠ N)
    (hc : c ∈ Set.Icc P Q) (hit : (T N)^[j+1] c = N)
    (x : ℝ) (hx : x ∈ Set.Icc P Q) :
    (T N)^[j+1] x = N - 2^(j+1) * |x-c| := by
  obtain ⟨s,hs,line⟩ := box_slope j avoid
  rw [Function.iterate_succ_apply', box_hit] at hit
  have hdiff : 2*(T N)^[j] x - N = (2*s)*(x-c) := by
    linarith only [line x hx c hc,hit]
  have hs' : |s| = 2^j := by
    rcases hs with rfl|rfl
    · exact abs_of_nonneg (by positivity)
    · rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [Function.iterate_succ_apply', box_abs, hdiff, abs_mul, abs_mul, hs',
    abs_of_pos (show (0:ℝ) < 2 by norm_num), pow_succ']

theorem box {n : ℕ} {P Q : ℝ} (hn : 2 ≤ n) (p : Peak (2^n) n P)
    (q : Peak (2^n) n Q) (hp : (2:ℝ)^n < 2*P) (pq : P < Q) :
    ∃ m i : ℕ, 1 < m ∧ m < n ∧ ∃ c : ℝ, c = ((↑(2*i+1 : ℕ) : ℝ) * 2^(n-m)) ∧
      P < c ∧ c < Q ∧
      (∀ x : ℝ, P ≤ x → x ≤ Q → (T (2^n))^[m] x = (2:ℝ)^n - 2^m * |x-c|) ∧
      (∀ x : ℝ, P ≤ x → x ≤ Q → ∀ j : ℕ, 0 < j → j < m → (T (2^n))^[j] x < x) := by
  classical
  let N : ℝ := 2^n
  let cut := fun j : ℕ => ∃ x ∈ Set.Icc P Q, (T N)^[j+1] x = N
  have ex : cut (n-1) := by
    refine ⟨P,⟨le_rfl,pq.le⟩,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact p.2.2.1
  have existsCut : ∃ i, cut i := ⟨_,ex⟩
  let j := Nat.find existsCut
  have hj : j ≤ n-1 := Nat.find_min' existsCut ex
  obtain ⟨c,hc,hit⟩ := show cut j from Nat.find_spec existsCut
  have avoid : ∀ i < j, ∀ x ∈ Set.Icc P Q, (T N)^[i+1] x ≠ N :=
    fun i hi x hx he => Nat.find_min existsCut hi ⟨x,hx,he⟩
  have fold := box_formula avoid hc hit
  have hjp : 0 < j := by
    by_contra! hz
    have he : j = 0 := by omega
    rw [he, Function.iterate_one, box_hit] at hit
    change N < 2*P at hp
    linarith only [hc.1,hp,hit]
  have hjn : j+1 < n := by
    by_contra! hz
    have he : j+1 = n := by omega
    have unique (x : ℝ) (hx : x ∈ Set.Icc P Q) (h : (T N)^[n] x = N) : x = c := by
      rw [← he,fold x hx] at h
      have hmul : (2:ℝ)^(j+1) * |x-c| = 0 := by linarith only [h]
      exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by positivity)))
    exact pq.ne ((unique P ⟨le_rfl,pq.le⟩ p.2.2.1).trans
      (unique Q ⟨pq.le,le_rfl⟩ q.2.2.1).symm)
  have pc : P < c := by
    refine lt_of_le_of_ne hc.1 ?_
    intro eq
    rw [←eq] at hit
    exact (p.2.2.2 _ (by omega : 0 < j+1) hjn).not_ge (p.2.1.le.trans hit.ge)
  have cq : c < Q := by
    refine lt_of_le_of_ne hc.2 ?_
    intro eq
    rw [eq] at hit
    exact (q.2.2.2 _ (by omega : 0 < j+1) hjn).not_ge (q.2.1.le.trans hit.ge)
  obtain ⟨i,hi⟩ := box_center (n := n) (m := j+1) (by omega) hjn.le hit
  refine ⟨j+1,i,by omega,hjn,c,hi,pc,cq,fun x a b => fold x ⟨a,b⟩,?_⟩
  intro x a b k hk hkj
  have kn : k < n := by omega
  exact box_early pq.le (fun t ht => avoid t (by omega))
    (p.2.2.2 k hk kn) (q.2.2.2 k hk kn) x ⟨a,b⟩

end BrgcPeak

namespace BrgcPeak

def turn (n t : ℕ) : ℕ :=
  if t < 2 ^ (n - 1) then 2 * t + t % 2 else 2 * (2 ^ n - 1 - t) + t % 2

def topRank (n t : ℕ) : Prop :=
  ∀ j : ℕ, j < n → (turn n)^[j] t ≤ t

lemma twice {n : ℕ} (hn : 2 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

lemma fours {n : ℕ} (hn : 2 ≤ n) : 2 ^ n = 4 * 2 ^ (n - 2) := by
  rw [show 4 = (2:ℕ)^2 by decide, ← pow_add, show 2 + (n-2) = n by omega]

lemma turn_lt {n t : ℕ} (hn : 2 ≤ n) (ht : t < 2^n) : turn n t < 2^n := by
  have := twice hn
  unfold turn
  split <;> omega

lemma turn_iter {n t : ℕ} (hn : 2 ≤ n) (ht : t < 2^n) (j : ℕ) :
    (turn n)^[j] t < 2 ^ n ∧ (turn n)^[j] t % 2 = t % 2 ∧
      (bitword_rotate n)^[j] (brgc_word t) = brgc_word ((turn n)^[j] t) := by
  induction j with
  | zero => exact ⟨ht, rfl, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2.2]
    refine ⟨turn_lt hn ih.1, ?_, ?_⟩
    · rw [turn]
      have htpar := ih.2.1
      split <;> omega
    · have h : brgc_inverse n (bitword_rotate n (brgc_word ((turn n)^[j] t))) =
          turn n ((turn n)^[j] t) := brgc_inverse_rotate_tent_formula n _ hn ih.1
      have hw : bitword_rotate n (brgc_word ((turn n)^[j] t)) < 2^n := by
        have u := brgc_word_lt_two_pow ih.1
        have hp := twice hn
        have hd : brgc_word ((turn n)^[j] t) / 2^(n-1) ≤ 1 := by
          have hx := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (n-1))).2
            (show brgc_word ((turn n)^[j] t) < 2 * 2^(n-1) by omega)
          omega
        have hmod := Nat.mod_lt (2 * brgc_word ((turn n)^[j] t)) (Nat.two_pow_pos n)
        have hev : (2 * brgc_word ((turn n)^[j] t) % 2 ^ n) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ (⟨2^(n-1), hp⟩ : 2 ∣ 2 ^ n)]
          simp
        unfold bitword_rotate
        omega
      rw [← h, brgc_word_inverse hw]

lemma rot_inv {n t : ℕ} (hn : 2 ≤ n) (ht : t < 2^n) (j : ℕ) :
    brgc_inverse n ((bitword_rotate n)^[j] (brgc_word t)) = (turn n)^[j] t := by
  rw [(turn_iter hn ht j).2.2, brgc_inverse_word (turn_iter hn ht j).1]

lemma turnword {n t : ℕ} (hn : 2 ≤ n) (ht : t < 2^n) :
    bitword_rotate n (brgc_word t) = brgc_word (turn n t) := (turn_iter hn ht 1).2.2

lemma first_half {n t : ℕ} (hp : n.Prime) (hn : 3 ≤ n) (h : brgc_necklace_first_rank n t) :
    t < 2^(n-1) := by
  by_contra! ht
  have hn' := hp.two_le
  have ha := brgc_necklace_first_rank_min_rotations hn' h 1 (by omega)
  have hb := brgc_necklace_first_rank_min_rotations hn' h 2 (by omega)
  rw [rot_inv hn' h.1] at ha hb
  change t ≤ turn n t at ha
  change t ≤ turn n (turn n t) at hb
  have hne : turn n t ≠ t := by
    intro he
    apply bitword_is_aperiodic_of_prime n (brgc_word t) hp (brgc_word_lt_two_pow h.1)
      h.2.1 h.2.2.1 1 (by omega) (by omega)
    change bitword_rotate n (brgc_word t) = _
    rw [turnword hn' h.1, he]
  have hlt := turn_lt hn' h.1
  have hst := h.1
  rw [turn, if_neg (by omega : ¬ turn n t < 2^(n-1))] at hb
  have hdef : turn n t = 2 * (2 ^ n - 1 - t) + t % 2 := by
    rw [turn, if_neg (by omega)]
  omega

lemma turn_top_basic {n q : ℕ} (hn : 2 ≤ n) (hq : q < 2^n)
    (hu : 3 * 2^n ≤ 4 * q) :
    turn n q < q ∧ 0 < brgc_word q ∧ brgc_word q < 2^n - 1 := by
  have hN := fours hn
  have hN0 := Nat.two_pow_pos n
  have hN1 := twice hn
  have hq1 : turn n q < q := by
    rw [turn, if_neg (by omega)]
    omega
  have hw := brgc_word_lt_two_pow hq
  refine ⟨hq1, Nat.pos_of_ne_zero ((brgc_word_eq_zero_iff q).not.mpr (by omega)), ?_⟩
  by_contra! hh
  have he : bitword_rotate n (brgc_word q) = brgc_word q := by
    rw [show brgc_word q = 2^n-1 by omega, brgc_aux_rotate_all_ones n (by omega)]
  have he' := congrArg (brgc_inverse n) he
  rw [turnword hn hq, brgc_inverse_word (turn_lt hn hq), brgc_inverse_word hq] at he'
  omega

lemma top_of_first {n q : ℕ} (hn : 2 ≤ n) (hq : q < 2^n) (hu : 3 * 2^n ≤ 4 * q)
    (h : brgc_necklace_first_rank n (turn n q)) : topRank n q := by
  obtain ⟨_, hp, hm⟩ := turn_top_basic hn hq hu
  have a := brgc_necklace_first_rank_rotation_max hn h (brgc_necklace_first_rank_word_odd hn h)
  have w : (bitword_rotate n)^[n - 1] (brgc_word (turn n q)) = brgc_word q := by
    rw [← turnword hn hq, ← Function.iterate_succ_apply, show (n-1).succ = n by omega]
    exact bitword_rotate_iterate_self n _ hn hp hm
  rw [w, brgc_inverse_word hq] at a
  intro j hj
  rw [← rot_inv hn hq]
  exact a j hj

lemma first_of_top {n q : ℕ} (hn : 2 ≤ n) (hq : q < 2^n) (hu : 3 * 2^n ≤ 4 * q)
    (h : topRank n q) : brgc_necklace_first_rank n (turn n q) := by
  obtain ⟨_, hp, hm⟩ := turn_top_basic hn hq hu
  obtain ⟨t, hf, ⟨j, hj, hrot⟩⟩ :=
    brgc_necklace_first_rank_exists_of_nonconstant n (brgc_word q) hn hp hm
  have hfmod := brgc_necklace_first_rank_mod_four hn hf
  have hj0 : j ≠ 0 := by
    rintro rfl
    change brgc_word q = brgc_word t at hrot
    have he := congrArg (brgc_inverse n) hrot
    rw [brgc_inverse_word hq, brgc_inverse_word hf.1] at he
    subst t
    have hmin := brgc_necklace_first_rank_min_rotations hn hf 1 (by omega)
    rw [rot_inv hn hq] at hmin
    exact (turn_top_basic hn hq hu).1.not_ge hmin
  let u := (turn n)^[j-1] q
  have huq : u ≤ q := h (j-1) (by omega)
  have hut : turn n u = t := by
    have he := congrArg (brgc_inverse n) hrot
    rw [rot_inv hn hq, brgc_inverse_word hf.1] at he
    dsimp [u]
    rw [← Function.iterate_succ_apply' (turn n) (j-1) q, show (j-1).succ = j by omega, he]
  have hup : u % 2 = q % 2 := (turn_iter hn hq (j-1)).2.1
  have hh := twice hn
  have hu2 : 2^(n-1) ≤ u := by
    by_contra! hz
    rw [turn, if_pos hz] at hut
    omega
  have hle : turn n q ≤ t := by
    rw [turn, if_neg (by omega : ¬q < 2^(n-1))]
    rw [turn, if_neg (by omega : ¬u < 2^(n-1))] at hut
    omega
  have hge : t ≤ turn n q := by
    by_contra! hh'
    apply hf.2.2.2 _ hh'
    refine ⟨j-1, by omega, ?_⟩
    rw [← turnword hn hq, ← Function.iterate_succ_apply, show (j-1).succ = j by omega]
    exact hrot
  rwa [show turn n q = t by omega]

lemma flip_top {n q : ℕ} (hp : n.Prime) (hq : q < 2^n) (hu : 3 * 2^n ≤ 4 * q)
    (h : topRank n q) : topRank n (q ^^^ 1) := by
  have hn := hp.two_le
  obtain ⟨_, hpos, hm⟩ := turn_top_basic hn hq hu
  have ap := bitword_is_aperiodic_of_prime n (brgc_word q) hp (brgc_word_lt_two_pow hq)
    (by omega) (by omega)
  have ma : ∀ j < n, brgc_inverse n ((bitword_rotate n)^[j] (brgc_word q)) ≤
      brgc_inverse n (brgc_word q) := by
    intro j hj
    rw [rot_inv hn hq, brgc_inverse_word hq]
    exact h j hj
  have a := brgc_inverse_flip_preserves_rotation_max n _ hn hpos hm ap ma
  have hf : q ^^^ 1 < 2^n := Nat.xor_lt_two_pow hq (Nat.one_lt_two_pow (by omega))
  have e : brgc_word (q ^^^ 1) = brgc_word q ^^^ 1 := brgc_word_xor q 1
  rw [← e, brgc_inverse_word hf] at a
  intro j hj
  rw [← rot_inv hn hf]
  exact a j hj

end BrgcPeak

namespace BrgcPeak

noncomputable def posn (n q : ℕ) : ℝ :=
  (2:ℝ)^n * (q + (↑(q%2) : ℝ)) / ((2:ℝ)^n - 1 + 2 * (↑(q%2) : ℝ))

lemma den_pos {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    0 < (2:ℝ)^n - 1 + 2 * (↑(q%2) : ℝ) := by
  have hv : 1 < (2 : ℝ)^n := one_lt_pow₀ (by norm_num) (by omega)
  linarith [Nat.cast_nonneg (α := ℝ) (q%2)]

lemma posn_mono {n a b : ℕ} (hn : 2 ≤ n) (h : a % 2 = b % 2) :
    posn n a < posn n b ↔ a < b := by
  unfold posn
  rw [h, div_lt_div_iff_of_pos_right (den_pos hn b), mul_lt_mul_iff_right₀ (by positivity)]
  simp

lemma posn_turn {n q : ℕ} (hn : 2 ≤ n) (hq : q < 2^n) :
    posn n (turn n q) = T (2^n) (posn n q) := by
  have den := den_pos hn q
  have hh := twice hn
  have hpar : turn n q % 2 = q % 2 := (turn_iter hn hq 1).2.1
  have ha : 2 * posn n q = (2*(2:ℝ)^n*(q + (↑(q%2) : ℝ))) /
      (2^n - 1 + 2 * (↑(q%2) : ℝ)) := by
    unfold posn
    rw [← mul_div_assoc, mul_assoc]
  unfold T
  simp only [posn] at ha ⊢
  rw [hpar]
  by_cases low : q < 2^(n-1)
  · have hnq : (2:ℝ)*q+1 ≤ 2^n := by exact_mod_cast (show 2*q+1 ≤ 2^n by omega)
    have lo : 2 * ((2:ℝ)^n * (q + (↑(q%2) : ℝ)) / (2^n - 1 + 2 * (↑(q%2) : ℝ))) ≤ 2^n := by
      rw [ha, div_le_iff₀ den]
      nlinarith only [mul_le_mul_of_nonneg_left hnq (by positivity : (0:ℝ) ≤ 2^n)]
    rw [min_eq_left (by linarith only [lo]), turn, if_pos low]
    push_cast
    ring
  · have hnq : (2:ℝ)^n ≤ 2*q := by exact_mod_cast (show 2^n ≤ 2*q by omega)
    have hi : (2:ℝ)^n ≤ 2 * ((2:ℝ)^n * (q + (↑(q%2) : ℝ)) / (2^n - 1 + 2 * (↑(q%2) : ℝ))) := by
      rw [ha, le_div_iff₀ den]
      nlinarith only [mul_le_mul_of_nonneg_left hnq (by positivity : (0:ℝ) ≤ 2^n),
        show (0:ℝ) < 2^n by positivity]
    rw [min_eq_right (by linarith only [hi]), turn, if_neg low]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : q ≤ 2^n-1),
      Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^n)]
    push_cast
    field_simp
    ring

lemma posn_iter {n q : ℕ} (hn : 2 ≤ n) (hq : q < 2^n) (j : ℕ) :
    posn n ((turn n)^[j] q) = (T (2^n))^[j] (posn n q) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', posn_turn hn
      (turn_iter hn hq j).1, ih]

lemma posn_strict {n q : ℕ} (hp : n.Prime) (hq : q < 2^n) (hu : 3 * 2^n ≤ 4 * q)
    (h : topRank n q) (j : ℕ) (hj : 0 < j) (hjn : j < n) :
    (T (2^n))^[j] (posn n q) < posn n q := by
  have hn := hp.two_le
  have a := turn_iter hn hq j
  rw [← posn_iter hn hq, posn_mono hn a.2.1]
  refine lt_of_le_of_ne (h j hjn) ?_
  intro he
  obtain ⟨_, hpos, hm⟩ := turn_top_basic hn hq hu
  apply bitword_is_aperiodic_of_prime n (brgc_word q) hp (brgc_word_lt_two_pow hq)
    (by omega) (by omega) j hj hjn
  rw [a.2.2, he]

lemma posn_near {n K : ℕ} (hn : 2 ≤ n) (hk : K < 2^n) (ho : K%2=1)
    (hpos : 1 < K) :
    ↑K - (1:ℝ) < posn n (K-1) ∧ posn n (K-1) < K ∧
    (K:ℝ) < posn n K ∧ posn n K < (K:ℝ)+1 := by
  have N : (1:ℝ) < 2^n := one_lt_pow₀ (by norm_num) (by omega)
  have klo : (1:ℝ) < K := by exact_mod_cast hpos
  have khi : (K:ℝ) < 2^n := by exact_mod_cast hk
  have ha : 0 < (2:ℝ)^n - 1 := by linarith
  have hb : 0 < (2:ℝ)^n - 1 + 2 := by linarith
  unfold posn
  rw [show (K-1)%2=0 by omega, ho, Nat.cast_sub (by omega : 1 ≤ K)]
  push_cast
  simp only [mul_zero, add_zero, mul_one, lt_div_iff₀ ha, div_lt_iff₀ ha,
    lt_div_iff₀ hb, div_lt_iff₀ hb]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end BrgcPeak

namespace BrgcPeak

lemma peak_of_tops {n K : ℕ} (hp : n.Prime) (hk : K < 2^n) (ho : K%2=1)
    (hu : 3 * 2^n ≤ 4 * (K-1)) (left : topRank n (K-1)) (right : topRank n K) :
    Peak (2^n) n (K:ℝ) := by
  have hn := hp.two_le
  have hN := Nat.two_pow_pos n
  have hhit : (T (2^n))^[n] (K:ℝ) = (2:ℝ)^n := by
    apply (lattice (by omega : 0 < n)).2
    refine ⟨K/2, by omega, ?_⟩
    exact_mod_cast (show K=2*(K/2)+1 by omega)
  obtain ⟨p0, p, q, q0⟩ := posn_near hn hk ho (by omega)
  refine ⟨by exact_mod_cast (show 0 < K by omega),by exact_mod_cast hk,hhit,?_⟩
  intro j hj hjn
  apply box_early (p.trans q).le _ (posn_strict hp (by omega : K-1 < 2^n)
    hu left j hj hjn) (posn_strict hp hk (by omega) right j hj hjn) _ ⟨p.le,q.le⟩
  intro i hij x hx hit
  have hz := after_top (by positivity : (0:ℝ) < 2^n) hit (by omega : i+1 < n)
  have hdist := dist_iter (2^n) K x n
  rw [hhit, hz, sub_zero, abs_of_pos (by positivity)] at hdist
  have hl : |(K:ℝ)-x| < 1 := abs_lt.mpr ⟨by linarith only [hx.2,q0],by linarith only [hx.1,p0]⟩
  exact hdist.not_gt (by simpa using mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^n))

lemma top_of_peak {n K : ℕ} (hn : 2 ≤ n) (hk : K < 2^n) (ho : K%2=1)
    (hpos : 1 < K) (h : Peak (2^n) n (K:ℝ)) : topRank n K := by
  obtain ⟨_,_,q,_⟩ := posn_near hn hk ho hpos
  have hu : ((2:ℝ)^n+1) * (posn n K - K) = (2:ℝ)^n-K := by
    unfold posn
    rw [ho, Nat.cast_one, mul_one, show (2:ℝ)^n -1 + 2 = 2^n+1 by ring]
    field_simp
    ring
  intro j hj
  by_cases jz : j = 0
  · subst j; exact le_rfl
  apply le_of_lt
  rw [← posn_mono hn (turn_iter hn hk j).2.1, posn_iter hn hk]
  have hsmall := h.2.2.2 j (by omega) hj
  have hback := h.2.2.2 (n-j) (by omega) (by omega)
  have hlow := dist_iter (2^n) ((T (2^n))^[j] (K:ℝ)) K (n-j)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, h.2.2.1,
    abs_of_neg (sub_neg.mpr hsmall)] at hlow
  have hleft := le_abs_self ((2:ℝ)^n - (T (2^n))^[n-j] (K:ℝ))
  have hclose : (2:ℝ)^j * (posn n K - K) < K - (T (2^n))^[j] (K:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^(n-j))
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
    linarith only [hu, q, hback, hlow, hleft]
  have hdist := dist_iter (2^n) (posn n K) K j
  rw [abs_of_pos (sub_pos.mpr q)] at hdist
  have hs := (le_abs_self _).trans_lt (hdist.trans_lt hclose)
  linarith only [hs, q]

lemma peak_high {N x : ℝ} {n : ℕ} (hn : 3 ≤ n) (h : Peak N n x) :
    3*N < 4*x := by
  have a : T N x < x := h.2.2.2 1 (by omega) (by omega)
  have b : T N (T N x) < x := h.2.2.2 2 (by omega) (by omega)
  have p := h.1
  unfold T at a b
  rw [min_lt_iff] at a
  have lo : 2*(N-x) < x := a.resolve_left (by linarith)
  rw [min_eq_right (by linarith : 2*(N-x) ≤ 2*x), min_lt_iff] at b
  rcases b with b | b <;> linarith

lemma turn_pair {n K i : ℕ} (hn : 2 ≤ n) (hk : K + (2*i+1) = 2^n)
    (hu : 3*2^n ≤ 4*(K-1)) :
    turn n K = 4*i+1 ∧ turn n (K-1) = 4*i+2 := by
  have hh := twice hn
  unfold turn
  rw [if_neg (by omega : ¬K < 2^(n-1)), if_neg (by omega : ¬K-1 < 2^(n-1))]
  constructor <;> omega

theorem paired {n i : ℕ} (hp : n.Prime) (hn : 3 ≤ n) (hi : 4*i+1 < 2^n)
    (h : Peak (2^n) n ((2:ℝ)^n - ↑(2*i+1 : ℕ))) :
    brgc_necklace_first_rank n (4*i+1) ∧ brgc_necklace_first_rank n (4*i+2) := by
  let K := 2^n - (2*i+1)
  have hK : K + (2*i+1) = (2:ℕ)^n := Nat.sub_add_cancel (by omega)
  have hk : K < 2^n := by omega
  have p2 := hp.two_le
  have hh := twice p2
  have h4 := fours p2
  have h8 := fours (show 2 ≤ n-1 by omega)
  have ho : K%2=1 := by omega
  have ek : (K:ℝ) = (2:ℝ)^n - ↑(2*i+1 : ℕ) := by
    unfold K
    rw [Nat.cast_sub (by omega : 2*i+1 ≤ (2:ℕ)^n), Nat.cast_pow, Nat.cast_ofNat]
  rw [← ek] at h
  have hk3 : 3 * 2^n < 4 * K := by exact_mod_cast peak_high hn h
  have hu : 3*2^n ≤ 4*(K-1) := by omega
  obtain ⟨a,b⟩ := turn_pair p2 hK hu
  have rt := top_of_peak p2 hk ho (by omega) h
  have lt := flip_top hp hk (by omega) rt
  rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr ho)] at lt
  rw [← a, ← b]
  exact ⟨first_of_top p2 hk (by omega) rt,first_of_top p2 (by omega) hu lt⟩

theorem bridge {n i : ℕ} (hp : n.Prime) (hn : 3 ≤ n) (hi : 4*i+1 < 2^n) :
    (brgc_necklace_first_rank n (4*i+1) ∨ brgc_necklace_first_rank n (4*i+2)) ↔
    Peak (2^n) n ((2:ℝ)^n - ↑(2*i+1 : ℕ)) := by
  refine ⟨?_,fun he => Or.inl (paired hp hn hi he).1⟩
  intro h
  let K := 2^n - (2*i+1)
  have hK : K + (2*i+1) = (2:ℕ)^n := Nat.sub_add_cancel (by omega)
  have hk : K < 2^n := by omega
  have p2 := hp.two_le
  have hh := twice p2
  have h4 := fours p2
  have h8 := fours (show 2 ≤ n-1 by omega)
  have ho : K%2=1 := by omega
  have ek : (K:ℝ) = (2:ℝ)^n - ↑(2*i+1 : ℕ) := by
    unfold K
    rw [Nat.cast_sub (by omega : 2*i+1 ≤ (2:ℕ)^n), Nat.cast_pow, Nat.cast_ofNat]
  rw [← ek]
  have hfirst : 4*i+1 < 2^(n-1) := by
    rcases h with h | h
    · exact first_half hp hn h
    · have := first_half hp hn h; omega
  have hu : 3*2^n ≤ 4*(K-1) := by omega
  obtain ⟨a,b⟩ := turn_pair p2 hK hu
  rw [← a, ← b] at h
  have right : topRank n K := by
    rcases h with h | h
    · exact top_of_first p2 hk (by omega) h
    · have l := top_of_first p2 (by omega : K-1 < 2^n) hu h
      have t := flip_top hp (by omega : K-1 < 2^n) hu l
      rwa [Nat.xor_one_of_even (Nat.even_iff.mpr (by omega : (K-1)%2=0)),
        Nat.sub_add_cancel (by omega : 1 ≤ K)] at t
  have left := flip_top hp hk (by omega) right
  rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr ho)] at left
  exact peak_of_tops hp hk ho hu left right

end BrgcPeak

/-- Let n be an odd prime and 4i+1 < 2^n. Both ranks 4i+1 and 4i+2 are first occurrences of nonconstant necklaces if and only if 2^n−(2i+1) is a peak of depth n for the tent map at height 2^n. Either rank alone implies both. -/
theorem brgc_tent_peak_pair {n i : ℕ} (hp : n.Prime) (hn : 3 ≤ n) (hi : 4*i+1 < 2^n) :
    ((brgc_necklace_first_rank n (4*i+1) ∨ brgc_necklace_first_rank n (4*i+2)) ↔
       BrgcPeak.Peak (2^n) n ((2:ℝ)^n - ↑(2*i+1 : ℕ))) ∧
    (BrgcPeak.Peak (2^n) n ((2:ℝ)^n - ↑(2*i+1 : ℕ)) →
       brgc_necklace_first_rank n (4*i+1) ∧ brgc_necklace_first_rank n (4*i+2)) := by
  exact ⟨BrgcPeak.bridge hp hn hi, BrgcPeak.paired hp hn hi⟩
