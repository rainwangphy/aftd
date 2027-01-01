import AFTD.Prelude
import AFTD.Kb.Tcs.UlamSparseShifts
import AFTD.Kb.Tcs.UlamResidualCoupling

/-!
# ulam_conditioned_shifts

Topic: combinatorics   Node: 4d47fa66e850

Provenance: helper lemma. IN-3823, OP-4544. arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See state/campaigns/ulam_anticode_conjecture/coupling.md. One-sided conditional coupling needed for ulam_short_exterior. Finite version of the conditional priority argument in Sections 1, 2 and 7.

Take N=(n+2)^6 cyclic cells and D≥2^54(1+ceil(log₂(n+1))). A nonempty set X of length n strings with log(N^n/|X|)≤J+1 admits a coupling with the uniform string. Given the left string the right cells are independent with laws R. The mean number of marked indices is at most 16(J+1). At marks the right law is uniform. Except on at most one eighth of X every unmarked cell pair sums modulo N to one of the same D shifts.
-/

set_option maxHeartbeats 1200000
section

namespace USeq
open Finset
open scoped Classical

section
variable {n N : ℕ} [NeZero N]

private noncomputable def pool (X : Finset (Fin n → ZMod N)) (k : ℕ)
    (x : Fin n → ZMod N) :=
  X.filter fun y => ∀ j : Fin n, j.val < k → x j = y j

private lemma pool_ne (X : Finset (Fin n → ZMod N)) {x : Fin n → ZMod N}
    (hx : x ∈ X) (k : ℕ) : (pool X k x).Nonempty :=
  ⟨x, mem_filter.mpr ⟨hx, fun _ _ => rfl⟩⟩

private lemma pool_same (X : Finset (Fin n → ZMod N)) {k : ℕ}
    {x y : Fin n → ZMod N} (same : ∀ j : Fin n, j.val < k → x j = y j) :
    pool X k x = pool X k y := by
  ext z
  simp only [pool, mem_filter]
  exact and_congr_right fun _ =>
    ⟨fun h j hj => (same j hj).symm.trans (h j hj),
     fun h j hj => (same j hj).trans (h j hj)⟩

private lemma pool_succ (X : Finset (Fin n → ZMod N)) (i : Fin n)
    (x : Fin n → ZMod N) :
    (pool X i.val x).filter (fun y => y i = x i) = pool X (i.val + 1) x := by
  ext y
  simp only [pool, mem_filter]
  constructor
  · rintro ⟨⟨hy, pre⟩, last⟩
    refine ⟨hy, ?_⟩
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with low | eq
    · exact pre j low
    · have ji : j = i := Fin.ext eq
      subst j
      exact last.symm
  · rintro ⟨hy, pre⟩
    exact ⟨⟨hy, fun j hj => pre j (by omega)⟩, (pre i (by omega)).symm⟩

private noncomputable def law (X : Finset (Fin n → ZMod N)) (i : Fin n)
    (x : Fin n → ZMod N) (a : ZMod N) : ℝ :=
  if (pool X i.val x).Nonempty then
    (((pool X i.val x).filter fun y => y i = a).card : ℝ) / (pool X i.val x).card
  else (1 : ℝ) / N

private lemma law_prefix (X : Finset (Fin n → ZMod N)) (i : Fin n)
    (x y : Fin n → ZMod N) (same : ∀ j, j < i → x j = y j) :
    law X i x = law X i y := by
  funext a
  unfold law
  rw [pool_same X (k := i.val) (x := x) (y := y) (fun j hj => same j (Fin.lt_def.mpr hj))]

private lemma law_mean (X : Finset (Fin n → ZMod N)) (i : Fin n)
    (x : Fin n → ZMod N) (ne : (pool X i.val x).Nonempty) (F : ZMod N → ℝ) :
    (∑ a, law X i x a * F a) =
      (∑ y ∈ pool X i.val x, F (y i)) / (pool X i.val x).card := by
  rw [← sum_fiberwise' (pool X i.val x) (fun y => y i) F, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_const, nsmul_eq_mul, law, if_pos ne]
  ring

private lemma law_total (X : Finset (Fin n → ZMod N)) (i : Fin n)
    (x : Fin n → ZMod N) : ∑ a, law X i x a = 1 := by
  by_cases ne : (pool X i.val x).Nonempty
  · have hc : ((pool X i.val x).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ne).ne'
    simpa only [mul_one, sum_const, nsmul_eq_mul, div_self hc] using
      law_mean X i x ne (fun _ => 1)
  · have nn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp only [law, if_neg ne, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_div_cancel₀ 1 nn

-- The ordered pairs in the same prefix fibre are closed under transposition.
private lemma exchange (X : Finset (Fin n → ZMod N)) (k : ℕ)
    (F : (Fin n → ZMod N) → (Fin n → ZMod N) → ℝ) :
    (∑ x ∈ X, ∑ y ∈ pool X k x, F x y) = ∑ x ∈ X, ∑ y ∈ pool X k x, F y x := by
  simp only [pool, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have hs : (∀ j : Fin n, j.val < k → x j = y j) ↔
      (∀ j : Fin n, j.val < k → y j = x j) :=
    ⟨fun e j hj => (e j hj).symm, fun e j hj => (e j hj).symm⟩
  simp only [hs]

private lemma average (X : Finset (Fin n → ZMod N)) (i : Fin n)
    (F : (Fin n → ZMod N) → ZMod N → ℝ)
    (same : ∀ x y : Fin n → ZMod N, (∀ j, j < i → x j = y j) → F x = F y) :
    (∑ x ∈ X, ∑ a, law X i x a * F x a) = ∑ x ∈ X, F x (x i) := by
  calc
    _ = ∑ x ∈ X, ∑ y ∈ pool X i.val x, F x (y i) / (pool X i.val x).card := by
      refine sum_congr rfl fun x hx => ?_
      rw [law_mean X i x (pool_ne X hx _) (F x), Finset.sum_div]
    _ = ∑ x ∈ X, ∑ y ∈ pool X i.val x, F y (x i) / (pool X i.val y).card :=
      exchange X i.val (fun x y => F x (y i) / (pool X i.val x).card)
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      have hc : ((pool X i.val x).card : ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr (pool_ne X hx i.val)).ne'
      calc
        _ = ∑ _y ∈ pool X i.val x, F x (x i) / (pool X i.val x).card := by
          refine sum_congr rfl fun y hy => ?_
          have pre : ∀ j : Fin n, j.val < i.val → x j = y j := (mem_filter.mp hy).2
          rw [← pool_same X pre, ← same x y (fun j hj => pre j (Fin.lt_def.mp hj))]
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]

private lemma average_all (X : Finset (Fin n → ZMod N))
    (F : Fin n → (ZMod N → ℝ) → ZMod N → ℝ) :
    (∑ x ∈ X, ∑ i, ∑ a, law X i x a * F i (law X i x) a) =
      ∑ x ∈ X, ∑ i, F i (law X i x) (x i) := by
  calc
    _ = ∑ i, ∑ x ∈ X, ∑ a, law X i x a * F i (law X i x) a := sum_comm
    _ = ∑ i, ∑ x ∈ X, F i (law X i x) (x i) := by
      refine sum_congr rfl fun i _ => average X i (fun x => F i (law X i x)) ?_
      intro x y h
      rw [law_prefix X i x y h]
    _ = _ := sum_comm

-- The logarithms of the successive fibre cardinalities telescope on each path.
private lemma log_path (X : Finset (Fin n → ZMod N)) (xn : X.Nonempty)
    (x : Fin n → ZMod N) (hx : x ∈ X) :
    (∑ i, Real.log ((N : ℝ) * law X i x (x i))) = Real.log ((N : ℝ)^n / X.card) := by
  let w (k : ℕ) := Real.log ((pool X k x).card : ℝ)
  have cnz (k : ℕ) : ((pool X k x).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (pool_ne X hx k)).ne'
  have nn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have xnz : (X.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr xn).ne'
  have step (i : Fin n) : Real.log ((N : ℝ) * law X i x (x i)) =
      Real.log (N : ℝ) + (w (i.val + 1) - w i.val) := by
    dsimp only [w]
    rw [law, if_pos (pool_ne X hx i.val), pool_succ,
      Real.log_mul nn (div_ne_zero (cnz _) (cnz _)), Real.log_div (cnz _) (cnz _)]
  have tel : (∑ i : Fin n, (w (i.val + 1) - w i.val)) = w n - w 0 :=
    (Fin.sum_univ_eq_sum_range (fun k => w (k + 1) - w k) n).trans (sum_range_sub w n)
  have c0 : pool X 0 x = X := by simp [pool]
  have cn : pool X n x = {x} := by
    ext y
    constructor
    · intro hy
      exact mem_singleton.mpr (funext fun j => ((mem_filter.mp hy).2 j j.isLt).symm)
    · intro hy
      rw [mem_singleton.mp hy]
      exact mem_filter.mpr ⟨hx, fun _ _ => rfl⟩
  simp_rw [step]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, tel]
  dsimp only [w]
  rw [cn, c0, card_singleton, Nat.cast_one, Real.log_one,
    Real.log_div (pow_ne_zero _ nn) xnz, Real.log_pow]
  ring

private lemma product_mean (X : Finset (Fin n → ZMod N))
    (K : Fin n → (ZMod N → ℝ) → ZMod N → ℝ)
    (hK : ∀ i x, ∑ j, law X i x j * K i (law X i x) j = (1 : ℝ) / N) :
    (∑ x ∈ X, ∏ i, K i (law X i x) (x i)) = X.card * ((1 : ℝ) / N)^n := by
  let I (k : ℕ) := univ.filter fun i : Fin n => i.val < k
  let W (k : ℕ) (x : Fin n → ZMod N) := ∏ j ∈ I k, K j (law X j x) (x j)
  have bump (k : ℕ) (hk : k < n) :
      (∑ x ∈ X, W (k + 1) x) = (∑ x ∈ X, W k x) * ((1 : ℝ) / N) := by
    let i : Fin n := ⟨k, hk⟩
    have ins : I (k + 1) = insert i (I k) := by
      ext j
      simp only [I, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change j.val < k + 1 ↔ j.val = k ∨ j.val < k
      omega
    have out : i ∉ I k := by simp [I, i]
    have pre (x y : Fin n → ZMod N) (h : ∀ j, j < i → x j = y j) :
        W k x = W k y := by
      refine prod_congr rfl fun j hj => ?_
      have ji : j < i := Fin.lt_def.mpr (mem_filter.mp hj).2
      rw [h j ji, law_prefix X j x y (fun a aj => h a (aj.trans ji))]
    let F (x : Fin n → ZMod N) (a : ZMod N) := W k x * K i (law X i x) a
    have sameF (x y : Fin n → ZMod N) (h : ∀ j, j < i → x j = y j) : F x = F y := by
      funext a
      dsimp only [F]
      rw [pre x y h, law_prefix X i x y h]
    calc
      _ = ∑ x ∈ X, F x (x i) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [F, W, ins, prod_insert out]
        exact mul_comm _ _
      _ = ∑ x ∈ X, ∑ j, law X i x j * F x j := (average X i F sameF).symm
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [← hK i x, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        dsimp only [F]
        ring
  have all (k : ℕ) (hk : k ≤ n) :
      (∑ x ∈ X, W k x) = X.card * ((1 : ℝ) / N)^k := by
    induction k with
    | zero => simp [W, I]
    | succ k ih =>
      rw [bump k (by omega), ih (by omega), pow_succ, mul_assoc]
  have top : I n = univ := filter_true_of_mem fun i _ => i.isLt
  simpa only [W, top] using all n le_rfl

end

lemma chain {n N : ℕ} [NeZero N] (X : Finset (Fin n → ZMod N)) (xn : X.Nonempty) :
    ∃ p : Fin n → (Fin n → ZMod N) → ZMod N → ℝ,
      (∀ i x j, 0 ≤ p i x j) ∧ (∀ i x, ∑ j, p i x j = 1) ∧
      (∀ i (x y : Fin n → ZMod N), (∀ j, j < i → x j = y j) → p i x = p i y) ∧
      (∀ i x, x ∈ X → 0 < p i x (x i)) ∧
      (∑ x ∈ X, ∑ i, ∑ j, p i x j * Real.log (N * p i x j)) =
        X.card * Real.log ((N : ℝ)^n / X.card) ∧
      (∀ B : Fin n → (ZMod N → ℝ) → Finset (ZMod N),
        (∑ x ∈ X, ((univ.filter fun i => x i ∈ B i (p i x)).card : ℝ)) =
         ∑ x ∈ X, ∑ i, ∑ j ∈ B i (p i x), p i x j) ∧
      ∀ K : Fin n → (ZMod N → ℝ) → ZMod N → ℝ,
        (∀ i x, ∑ j, p i x j * K i (p i x) j = (1 : ℝ) / N) →
        (∑ x ∈ X, ∏ i, K i (p i x) (x i)) = X.card * ((1 : ℝ) / N)^n := by
  refine ⟨law X, ?_, law_total X, law_prefix X, ?_, ?_, ?_, product_mean X⟩
  · intro i x j
    unfold law
    split <;> positivity
  · intro i x hx
    rw [law, if_pos (pool_ne X hx i.val), pool_succ]
    exact div_pos (Nat.cast_pos.mpr (card_pos.mpr (pool_ne X hx _)))
      (Nat.cast_pos.mpr (card_pos.mpr (pool_ne X hx _)))
  · refine (average_all X (fun _ p a => Real.log (N * p a))).trans ?_
    calc
      _ = ∑ _x ∈ X, Real.log ((N : ℝ)^n / X.card) :=
        sum_congr rfl (fun x hx => log_path X xn x hx)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  · intro B
    have eq := average_all X (fun i p a => if a ∈ B i p then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem_eq] at eq
    refine Eq.trans ?_ eq.symm
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end USeq

end

section

namespace USeq
open Finset

private lemma flag_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z * Real.log z - z + 1 := by
  rcases hz.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h) h.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at hl
    linarith only [hl]

private lemma flag_large {z : ℝ} (hz : 2 < z) :
    z ≤ 8 * (z * Real.log z - z + 1) := by
  have hp : 0 < z := by linarith only [hz]
  have ht : (5 : ℝ)/8 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < 2 by norm_num) hp)
  rw [Real.log_div (by norm_num) hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h
  linarith only [hz, h, mul_le_mul_of_nonneg_right ht hp.le]

private lemma flag_mass {N : ℕ} [NeZero N] (p : ZMod N → ℝ) (bad : Finset (ZMod N)) :
    (∑ i, if i ∈ bad then p i else 0) = ∑ i ∈ bad, p i := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

private lemma flag_cost {N : ℕ} [NeZero N] (p : ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (bad : Finset (ZMod N)) (large : ∀ i ∈ bad, 2 < (N : ℝ) * p i) :
    (∑ i ∈ bad, p i) ≤ 8 * (∑ i, p i * Real.log (N * p i)) := by
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have total :
      (∑ i, ((N : ℝ) * (p i * Real.log (N * p i)) - N * p i + 1)) =
        (N : ℝ) * (∑ i, p i * Real.log (N * p i)) := by
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, pt,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  refine le_of_mul_le_mul_left ?_ np
  calc
    _ = ∑ i, (N : ℝ) * (if i ∈ bad then p i else 0) := by
      rw [← mul_sum, flag_mass p bad]
    _ ≤ ∑ i, 8 * ((N : ℝ) * (p i * Real.log (N * p i)) - N * p i + 1) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ bad
      · simpa only [if_pos hi, mul_assoc] using flag_large (large i hi)
      · rw [if_neg hi, mul_zero, ← mul_assoc]
        exact mul_nonneg (by norm_num) (flag_nonneg (mul_nonneg np.le (pn i)))
    _ = _ := by
      rw [← mul_sum, total]
      ring

lemma flags {N : ℕ} [NeZero N] (p : ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1) :
    ∃ (bad : Finset (ZMod N)) (u : ZMod N → ℝ) (r : ℝ),
      (∀ i, 0 ≤ u i) ∧ (∑ i, u i = 1) ∧ (∀ i, N * u i ≤ 5) ∧
      0 ≤ r ∧ (∀ i, (if i ∈ bad then (0 : ℝ) else p i) = r * u i) ∧
      (∑ i ∈ bad, p i) ≤ 16 * (∑ i, p i * Real.log (N * p i)) := by
  classical
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let B := univ.filter fun i => 2 < (N : ℝ) * p i
  have cost := flag_cost p pn pt B (fun _ hi => (mem_filter.mp hi).2)
  by_cases half : (∑ i ∈ B, p i) ≤ 1/2
  · let y (i : ZMod N) := if i ∈ B then (0 : ℝ) else p i
    let r := ∑ i, y i
    have total : r + (∑ i ∈ B, p i) = 1 := by
      unfold r
      rw [← flag_mass p B, ← sum_add_distrib]
      refine Eq.trans ?_ pt
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ B <;> simp [y, hi]
    have rp : 0 < r := by linarith only [total, half]
    have yn (i : ZMod N) : 0 ≤ y i := by
      unfold y
      split
      · exact le_rfl
      · exact pn i
    refine ⟨B, fun i => y i / r, r, fun i => div_nonneg (yn i) rp.le,
      ?_, ?_, rp.le, ?_, ?_⟩
    · rw [← Finset.sum_div]
      exact div_self rp.ne'
    · intro i
      have cap : (N : ℝ) * y i ≤ 2 := by
        by_cases hi : i ∈ B
        · simp [y, hi]
        · rw [show y i = p i from if_neg hi]
          exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [← mul_div_assoc, div_le_iff₀ rp]
      linarith only [cap, total, half]
    · intro i
      exact (mul_div_cancel₀ (y i) rp.ne').symm
    · have nonneg : 0 ≤ ∑ i ∈ B, p i := sum_nonneg fun i _ => pn i
      linarith only [cost, nonneg]
  · refine ⟨univ, fun _ => (N : ℝ)⁻¹, 0, fun _ => inv_nonneg.mpr np.le,
      ?_, ?_, le_rfl, ?_, ?_⟩
    · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ np.ne']
    · intro i
      rw [mul_inv_cancel₀ np.ne']
      norm_num
    · intro i
      simp
    · rw [pt]
      linarith only [cost, not_le.mp half]

end USeq

end

section
namespace USeq
open Finset USparse
variable {N D : ℕ} [NeZero N] {b : ℝ}

def Tests {ι : Type} (b : ℝ) (r : Fin D → ZMod N) (f : ι → ZMod N → ℝ) :=
  ∀ i, |∑ a, (f i (r a) - (∑ x, f i x)/(N:ℝ))| ≤ D*b

lemma tail {ι : Type} [Fintype ι]
    (D : ℕ) (bp : 0 < b) (bs : b ≤ 1)
    (f : ι → ZMod N → ℝ) (bd : ∀ i x, -1 ≤ f i x ∧ f i x ≤ 5)
    (Z : Finset (Fin D → ZMod N)) (bad : ∀ r ∈ Z, ¬Tests b r f) :
    (Z.card:ℝ)*Real.exp (D*b^2/1024) ≤ 2*Fintype.card ι*(N:ℝ)^D := by
  classical
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let m (i : ι) := (∑ x, f i x)/(N : ℝ)
  have bound (i : ι) : -1 ≤ m i ∧ m i ≤ 5 := by
    constructor
    · apply (le_div_iff₀ nn).mpr
      simpa [ZMod.card,mul_comm] using (sum_le_sum (s := univ) (fun x _ => (bd i x).1))
    · apply (div_le_iff₀ nn).mpr
      simpa [ZMod.card,mul_comm] using (sum_le_sum (s := univ) (fun x _ => (bd i x).2))
  have center (i : ι) : ∑ x, (f i x - m i) = 0 := by
    simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,m]
    field_simp
    <;> ring
  let H := fun i => Z.filter fun r => D*b ≤ |∑ a, (f i (r a)-m i)|
  have sub : Z ⊆ univ.biUnion H := by
    intro r hr
    obtain ⟨i,hi⟩ := not_forall.mp (bad r hr)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hr,(lt_of_not_ge hi).le⟩⟩
  have bound' : Z.card ≤ ∑ i, (H i).card := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ (∑ i, ((H i).card:ℝ))*Real.exp (D*b^2/1024) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bound') (Real.exp_pos _).le
    _ ≤ ∑ _i : ι, 2*(N:ℝ)^D := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      have p := sample_card D b bp bs (fun x => f i x - m i)
        (fun x => abs_le.mpr (by constructor <;> linarith [bd i x,bound i]))
        (center i) (H i) (fun r hr => (mem_filter.mp hr).2)
      rwa [ZMod.card] at p
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

lemma testWeights {ι : Type} [Fintype ι]
    (dp : 0 < D) (r : Fin D → ZMod N) (f : ι → ZMod N → ℝ) (hr : Tests b r f) :
    ∃ w : ZMod N → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, (∀ a, r a ≠ i) → w i = 0) ∧
      ∀ i, |∑ x, (w x - 1/N)*f i x| ≤ b := by
  have dn : (0 : ℝ) < D := by exact_mod_cast dp
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let m (i : ι) := (∑ x, f i x)/(N : ℝ)
  let w : ZMod N → ℝ := fun x => ∑ a, if x = r a then (1 : ℝ)/D else 0
  refine ⟨w,fun i => sum_nonneg fun a _ => by split <;> positivity,?_,?_⟩
  · intro i hi
    exact sum_eq_zero fun a _ => if_neg (Ne.symm (hi a))
  intro i
  have dot : ∑ x, w x * f i x = (∑ a, f i (r a))/(D : ℝ) := by
    simp only [w,sum_mul]
    rw [sum_comm,Finset.sum_div]
    refine sum_congr rfl (fun a _ => ?_)
    simp [ite_mul,div_eq_mul_inv,mul_comm]
  have id : (∑ x, (w x - 1/N)*f i x) =
      (∑ a, (f i (r a) - m i))/(D : ℝ) := by
    simp only [sub_mul,sum_sub_distrib,dot,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,m]
    field_simp
    <;> ring
  rw [id,abs_div,abs_of_pos dn,div_le_iff₀ dn,mul_comm]
  exact hr i

private lemma remTest (P g : ZMod N → ℝ)
    (err : |(∑ j, P j*g j) - 1/N*(∑ j, g j)| ≤ b)
    (small : ∑ j, g j ≤ N*b) :
    ∑ j, P j * g j ≤ 2*b := by
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have u := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 1/N by positivity)
  rw [← mul_assoc,one_div,inv_mul_cancel₀ nn.ne',one_mul] at u
  rw [one_div] at err
  linarith [(abs_le.mp err).2]

private lemma witness
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1)
    (r : Fin D → ZMod N)
    (p q : ZMod N → ℝ) (m : ZMod N → ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pb : ∀ i, N*p i ≤ 5) (qb : ∀ j, N*q j ≤ 5)
    (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b) :
    Tests b r (testFn p q m) → ∃ w : ZMod N → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, (∀ a, r a ≠ i) → w i = 0) ∧
      (∀ i, ∑ j, w (i+j) * m i j ≤ 2*b) ∧
      (∀ j, ∑ i, w (i+j) * m i j ≤ 2*b) ∧
      (∀ i, |(∑ j, w (i+j)*(N*q j)) - 1/N*(∑ j, N*q j)| ≤ b) ∧
      (∀ j, |(∑ i, w (i+j)*(N*p i)) - 1/N*(∑ i, N*p i)| ≤ b) ∧
      (∀ f g : ZMod N → ℝ, (∑ i, ∑ j, (w (i+j)-1/N)*f i*g j)^2 ≤
        (2*b)^2 * (∑ i, (f i)^2) * (∑ j, (g j)^2)) := by
  let F := testFn p q m
  intro tests
  obtain ⟨w,wp,wz,h⟩ := testWeights dp r F tests
  refine ⟨w,wp,wz,?_,?_,?_,?_,?_⟩
  · intro i
    exact remTest _ _ (right_err w (m i) i (h (4,i))) (mr i)
  · intro j
    exact remTest _ _ (left_err w (fun i => m i j) j (h (5,j))) (mc j)
  · intro i
    exact right_err w (fun j => N*q j) i (h (2,i))
  · intro j
    exact left_err w (fun i => N*p i) j (h (3,j))
  · have re (k : ZMod N) : |∑ x, (w x-1/N)*(ZMod.stdAddChar (x*k)).re| ≤ b :=
      h (0,k)
    have im (k : ZMod N) : |∑ x, (w x-1/N)*(ZMod.stdAddChar (x*k)).im| ≤ b :=
      h (1,k)
    exact spectral (fun x : ZMod N => w x-1/N) (2*b) (by positivity) (components (fun x => w x-1/N) re im)

lemma exactWeights {N D : ℕ} [NeZero N] {b : ℝ}
    (dp : 0 < D) (bp : 0 < b) (bs : b ≤ 1/20000)
    (r : Fin D → ZMod N)
    (p q : ZMod N → ℝ) (m : ZMod N → ZMod N → ℝ)
    (pn : ∀ i, 0 ≤ p i) (qn : ∀ j, 0 ≤ q j)
    (pt : ∑ i, p i = 1) (qt : ∑ j, q j = 1)
    (pb : ∀ i, N*p i ≤ 5) (qb : ∀ j, N*q j ≤ 5)
    (mb : ∀ i j, 0 ≤ m i j ∧ m i j ≤ 1)
    (mr : ∀ i, ∑ j, m i j ≤ N*b) (mc : ∀ j, ∑ i, m i j ≤ N*b) :
    Tests b r (testFn p q m) → ∃ L : ZMod N → ZMod N → ℝ, (∀ i j, 0 ≤ L i j) ∧
      (∀ i j, L i j ≠ 0 → m i j < 1 ∧ ∃ a, r a = i+j) ∧
      (∀ i, ∑ j, L i j = p i) ∧ (∀ j, ∑ i, L i j = q j) ∧
      ∀ (F G : ZMod N → ℝ), (∑ i, p i * F i) = 0 → (∑ j, q j * G j) = 0 →
      (∑ i, ∑ j, L i j * F i * G j)^2 ≤
        (800*b)^2 * (∑ i, p i * (F i)^2) * (∑ j, q j * (G j)^2) := by
  have nn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  intro tests
  obtain ⟨w,wp,wz,rr,rc,pr,pc,mix⟩ :=
    witness dp bp (by linarith) r p q m pn qn pb qb mb mr mc tests
  let P := fun i j => w (i+j)
  let R := fun i j => P i j * m i j
  let C := fun i j => (N:ℝ)*p i*q j*(P i j - R i j)
  have rn (i j) : 0 ≤ R i j := mul_nonneg (wp _) (mb i j).1
  have cn (i j) : 0 ≤ C i j := by
    have h : R i j ≤ P i j := mul_le_of_le_one_right (wp _) (mb i j).2
    exact mul_nonneg (mul_nonneg (mul_nonneg nn.le (pn i)) (qn j)) (sub_nonneg.mpr h)
  have row (i) := USparse.row_mask (P i) (R i) q N nn bp.le qn qt qb (rn i)
    (rr i) (pr i) (p i) (pn i)
  have col (j) : (1-200*b/10)*q j ≤ ∑ i, C i j ∧
      ∑ i, C i j ≤ (1+200*b/10)*q j := by
    have h := USparse.row_mask (fun i => P i j) (fun i => R i j) p N nn bp.le pn pt pb
      (fun i => rn i j) (rc j) (pc j) (q j) (qn j)
    have eq : (∑ i, C i j) = ∑ i, (N:ℝ)*q j*p i*(P i j-R i j) :=
      sum_congr rfl fun i _ => by unfold C; ring
    rw [eq]
    exact h
  obtain ⟨L,ln,lz,lr,lc,ml⟩ := ulam_residual_coupling p q C (200*b)
    (by positivity) (by linarith) pn qn pt qt cn (fun i => (row i).1) (fun i => (row i).2)
    (fun j => (col j).1) (fun j => (col j).2) (by
      intro F G
      have h := USparse.masked p q P R N b nn bp.le pn qn pb qb rn rr rc mix F G
      have u : (20*b)^2 ≤ (200*b)^2 := by nlinarith [sq_nonneg b]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right u (sum_nonneg fun i _ => mul_nonneg (pn i) (sq_nonneg _)))
        (sum_nonneg fun j _ => mul_nonneg (qn j) (sq_nonneg _))))
  refine ⟨L,ln,?_,lr,lc,?_⟩
  · intro i j nz
    have nnz := mt (lz i j) nz
    constructor
    · refine lt_of_le_of_ne (mb i j).2 ?_
      intro hm
      exact nnz (by simp [C,R,hm])
    · by_contra! h
      exact nnz (by simp [C,R,P,wz _ h])
  · rw [show (800:ℝ)*b = 4*(200*b) by ring]
    exact ml

end USeq

end

section
namespace USeq
open Finset USparse
variable {n N D : ℕ} [NeZero N]

def Law (p : ZMod N → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

noncomputable def unif (i : ZMod N) : ℝ := 1/N
lemma uniform : Law (N := N) unif := by
  have nn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨fun _ => by unfold unif; positivity,by simp [unif,ZMod.card,nn.ne']⟩

lemma flat (i : ZMod N) : N * unif i ≤ 5 := by
  have nn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold unif
  rw [one_div,mul_inv_cancel₀ nn.ne']
  norm_num

lemma prepare :
    ∃ (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ),
      ∀ p, Law p → Law (u p) ∧ (∀ i, N * u p i ≤ 5) ∧
        (∃ a : ℝ, ∀ i, (if i ∈ B p then (0:ℝ) else p i) = a * u p i) ∧
        (∑ i ∈ B p, p i) ≤ 16 * (∑ i, p i * Real.log (N * p i)) := by
  have h (p : ZMod N → ℝ) :
      ∃ (S : Finset (ZMod N)) (v : ZMod N → ℝ), Law p → Law v ∧ (∀ i, N * v i ≤ 5) ∧
        (∃ a : ℝ, ∀ i, (if i ∈ S then (0:ℝ) else p i) = a * v i) ∧
        (∑ i ∈ S, p i) ≤ 16 * (∑ i, p i * Real.log (N * p i)) := by
    by_cases hp : Law p
    · obtain ⟨B,u,r,a,b,c,_,d,e⟩ := flags p hp.1 hp.2
      exact ⟨B,u,fun _ => ⟨⟨a,b⟩,c,⟨r,d⟩,e⟩⟩
    exact ⟨∅,unif,fun h => (hp h).elim⟩
  choose B u ok using h
  exact ⟨B,u,ok⟩

def clean (r : Fin D → ZMod N) (u : ZMod N → ℝ) :=
  Tests (1/20000) r (testFn u unif (fun _ _ => 0))

lemma normalize (S : Finset (ZMod N)) (p u : ZMod N → ℝ)
    (pt : Law p) (defu : ∃ a : ℝ, ∀ i, (if i ∈ S then (0:ℝ) else p i) = a * u i)
    (r : Fin D → ZMod N) (dp : 0 < D) (ut : Law u) (ub : ∀ i, N*u i ≤ 5) :
    ∃ R : ZMod N → ZMod N → ℝ, (∀ i, Law (R i)) ∧ (∀ j, ∑ i, p i * R i j = 1/N) ∧
      (∀ i ∈ S, ∀ j, R i j = 1/N) ∧
      (clean r u → ∀ i ∉ S, 0 < p i → ∀ j, R i j ≠ 0 → ∃ h, r h = i+j) := by
  classical
  by_cases good : clean r u
  · obtain ⟨L,ln,lz,lr,lc,_⟩ := exactWeights dp (by norm_num : (0:ℝ) < 1/20000)
      le_rfl r u unif (fun _ _ => 0) ut.1 uniform.1 ut.2 uniform.2 ub flat
      (fun _ _ => ⟨le_rfl,zero_le_one⟩) (fun _ => by simp)
      (fun _ => by simp) good
    obtain ⟨a,dec⟩ := defu
    let R := fun i j => if i ∈ S ∨ u i = 0 then unif j else L i j / u i
    have zero (i) (h : u i = 0) (j) : L i j = 0 := by
      have le := single_le_sum (s := univ) (f := L i) (fun k _ => ln i k) (mem_univ j)
      exact le_antisymm (le.trans_eq ((lr i).trans h)) (ln i j)
    have bill (i) (j) : p i * R i j = p i * unif j + a * (L i j - u i * unif j) := by
      specialize dec i
      by_cases hi : i ∈ S
      · rw [if_pos hi] at dec
        simp only [R,if_pos (Or.inl hi)]
        have key : a*L i j = 0 := by
          rcases mul_eq_zero.mp dec.symm with e|e
          · rw [e,zero_mul]
          rw [zero i e j,mul_zero]
        rw [mul_sub,← mul_assoc a (u i),← dec,key,zero_mul,sub_zero,add_zero]
      rw [if_neg hi] at dec
      by_cases ui : u i = 0
      · simp [R,ui,zero i ui j]
      simp only [R,if_neg (not_or.mpr ⟨hi,ui⟩),dec]
      field_simp
      <;> ring
  
    refine ⟨R,?_,?_,?_,?_⟩
    · intro i
      by_cases u0 : i ∈ S ∨ u i = 0
      · simpa [R,u0] using (uniform (N:=N))
      refine ⟨fun j => by simp only [R,if_neg u0]; exact div_nonneg (ln i j) (ut.1 i),?_⟩
      simp only [R,if_neg u0,← sum_div,lr,div_self (not_or.mp u0).2]
    · intro j
      simp only [bill,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,pt.2,ut.2,lc,
        one_mul,sub_self,mul_zero,add_zero,unif]
    · exact fun i hi j => by simp [R,hi,unif]
    intro _ i hi hpos j nz
    have ui : u i ≠ 0 := by
      intro z
      have u' := dec i
      rw [if_neg hi,z,mul_zero] at u'
      exact hpos.ne' u'
    apply (lz i j ?_).2
    intro z
    exact nz (by simp [R,hi,ui,z])
  refine ⟨fun _ => unif,fun _ => uniform,fun j => ?_,fun _ _ _ => rfl,fun h => (good h).elim⟩
  rw [← sum_mul,pt.2,one_mul]
  rfl

lemma drawKernel (B : (ZMod N → ℝ) → Finset (ZMod N)) (u : (ZMod N → ℝ) → ZMod N → ℝ)
    (legal : ∀ p, Law p → Law (u p) ∧ (∀ i, N * u p i ≤ 5) ∧
        (∃ a : ℝ, ∀ i, (if i ∈ B p then (0:ℝ) else p i) = a * u p i) ∧
        (∑ i ∈ B p, p i) ≤ 16 * (∑ i, p i * Real.log (N * p i)))
    (r : Fin D → ZMod N) (dp : 0 < D) :
    ∃ R : (ZMod N → ℝ) → ZMod N → ZMod N → ℝ, ∀ p, Law p →
      (∀ i, Law (R p i)) ∧ (∀ j, ∑ i, p i * R p i j = 1/N) ∧
      (∀ i ∈ B p, ∀ j, R p i j = 1/N) ∧
      (clean r (u p) → ∀ i ∉ B p, 0 < p i → ∀ j, R p i j ≠ 0 → ∃ h, r h = i+j) := by
  have h (p : ZMod N → ℝ) : ∃ R : ZMod N → ZMod N → ℝ, Law p →
      (∀ i, Law (R i)) ∧ (∀ j, ∑ i, p i * R i j = 1/N) ∧
      (∀ i ∈ B p, ∀ j, R i j = 1/N) ∧
      (clean r (u p) → ∀ i ∉ B p, 0 < p i → ∀ j, R i j ≠ 0 → ∃ h, r h = i+j) := by
    by_cases hp : Law p
    · obtain ⟨ok,ub,rest,_⟩ := legal p hp
      obtain ⟨R,hr⟩ := normalize (B p) p (u p) hp rest r dp ok ub
      exact ⟨R,fun _ => hr⟩
    exact ⟨fun _ => unif,fun h => (hp h).elim⟩
  choose R hr using h
  exact ⟨R,hr⟩
end USeq

end

section
namespace USeq
open Finset USparse
variable {n N D : ℕ} [NeZero N]

lemma cost {n N D : ℕ} (nn : N=(n+2)^6) (big : 2^54*(1+Nat.clog 2 (n+1)) ≤ D) :
    (96:ℝ)*n*N ≤ Real.exp ((D:ℝ)*(1/20000)^2/1024) := by
  let k := Nat.clog 2 (n+1)
  have lower : n+1 ≤ 2^k := Nat.le_pow_clog (by decide) _
  have bound : 96*n*N ≤ 2^(16*(1+k)) := by
    have u : n+2 ≤ 2^(1+k) := by rw [pow_add]; omega
    rw [nn]
    calc
      _ ≤ 2^7 * 2^(1+k) * (2^(1+k))^6 := Nat.mul_le_mul
        (Nat.mul_le_mul (by decide) (by omega)) (Nat.pow_le_pow_left u _)
      _ = 2^(7+(1+k)+(1+k)*6) := by rw [pow_add _ (7+_),pow_add _ 7,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have down : 2^54*(1+(k:ℝ)) ≤ D := by exact_mod_cast big
  calc
    _ ≤ (2:ℝ)^(16*(1+k)) := by exact_mod_cast bound
    _ ≤ Real.exp 1 ^ (16*(1+k)) := pow_le_pow_left₀ (by norm_num) (by
      linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [down]

lemma singleShift (D : ℕ) (u : ZMod N → ℝ) (up : Law u) (ub : ∀ j, N*u j ≤ 5)
    (Z : Finset (Fin D → ZMod N)) (bad : ∀ r ∈ Z, ¬clean r u) :
    (Z.card:ℝ)*Real.exp ((D:ℝ)*(1/20000)^2/1024) ≤ 12*N*(N:ℝ)^D := by
  have bd := test_bound u unif (fun _ _ => 0) up.1 uniform.1 ub flat
    (fun _ _ => ⟨le_rfl,zero_le_one⟩)
  have h := tail D (by norm_num : (0:ℝ) < 1/20000) (by norm_num) _ bd Z bad
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card] at h
  push_cast at h
  exact h.trans_eq (by ring)

lemma shifts {α : Type} (X : Finset α) (v : Fin n → α → ZMod N → ℝ)
    (vp : ∀ i x, Law (v i x)) (vb : ∀ i x j, N*v i x j ≤ 5)
    (nn : N=(n+2)^6) (big : 2^54*(1+Nat.clog 2 (n+1)) ≤ D) :
    ∃ r : Fin D → ZMod N, ∃ Z ⊆ X, 8*Z.card ≤ X.card ∧
      ∀ x ∈ X, x ∉ Z → ∀ i, clean r (v i x) := by
  classical
  let H := Real.exp ((D:ℝ)*(1/20000)^2/1024)
  let fail (r : Fin D → ZMod N) (x : α) := ∃ i, ¬clean r (v i x)
  let F (x : α) := univ.filter fun r => fail r x
  let G (r : Fin D → ZMod N) := X.filter (fail r)
  let P := (N:ℝ)^D
  have one (x : α) : 8*((F x).card:ℝ) ≤ P := by
    let W := fun i => univ.filter fun r : Fin D → ZMod N => ¬clean r (v i x)
    have sub : F x ⊆ univ.biUnion W := by
      intro r hr
      obtain ⟨i,hi⟩ := (mem_filter.mp hr).2
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have h : (F x).card ≤ ∑ i, (W i).card := (card_le_card sub).trans card_biUnion_le
    have bound : ((F x).card:ℝ)*H ≤ n*(12*N*P) := by
      calc
        _ ≤ (∑ i, ((W i).card:ℝ))*H :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.exp_pos _).le
        _ ≤ ∑ _ : Fin n, 12*N*P := by
          rw [sum_mul]
          exact sum_le_sum fun i _ => singleShift D (v i x) (vp i x) (vb i x) (W i)
            (fun _ hr => (mem_filter.mp hr).2)
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_mul_le_mul_right _ (show 0 < H from Real.exp_pos _)
    have pay : 96*n*(N:ℝ) ≤ H := cost nn big
    have pp : 0 ≤ P := by unfold P; positivity
    linarith only [bound,mul_le_mul_of_nonneg_right pay pp]
  have eq : (∑ r, (G r).card) = ∑ x ∈ X, (F x).card := by
    simp only [F,G,card_filter]
    rw [sum_comm]
  obtain ⟨r,_,least⟩ := exists_min_image (univ : Finset (Fin D → ZMod N))
    (fun r => (G r).card) univ_nonempty
  have col : (∑ _ : Fin D → ZMod N, (G r).card) ≤ ∑ x ∈ X, (F x).card := by
    rw [← eq]
    exact sum_le_sum least
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,smul_eq_mul] at col
  refine ⟨r,G r,filter_subset _ _,?_,?_⟩
  · have pp : 0 < P := by
      have : 0 < N := NeZero.pos _
      unfold P; positivity
    have l : P*((G r).card:ℝ) ≤ ∑ x ∈ X, ((F x).card:ℝ) := by
      unfold P
      exact_mod_cast col
    have a := sum_le_sum (s := X) (fun x _ => one x)
    rw [← mul_sum,sum_const,nsmul_eq_mul] at a
    have b : (8:ℝ)*(G r).card ≤ X.card :=
      le_of_mul_le_mul_right (by linarith only [l,a]) pp
    exact_mod_cast b
  intro x hx ng i
  exact of_not_not fun h => ng (mem_filter.mpr ⟨hx,i,h⟩)

end USeq

end

open Finset

theorem ulam_conditioned_shifts {n N D J : ℕ} [NeZero N] (nn : N=(n+2)^6)
    (big : 2^54*(1+Nat.clog 2 (n+1)) ≤ D)
    (X : Finset (Fin n → ZMod N)) (nx : X.Nonempty)
    (mass : Real.log ((N:ℝ)^n/X.card) ≤ J+1) :
    ∃ (r : Fin D → ZMod N) (S : (Fin n → ZMod N) → Finset (Fin n))
      (Z : Finset (Fin n → ZMod N)) (R : (Fin n → ZMod N) → Fin n → ZMod N → ℝ),
      8*Z.card ≤ X.card ∧
      (∑ x ∈ X, ((S x).card:ℝ)) ≤ X.card*((256*(J+1):ℕ):ℝ)/16 ∧
      (∀ x i, (∀ j, 0 ≤ R x i j) ∧ ∑ j, R x i j = 1) ∧
      (∀ y : Fin n → ZMod N, (∑ x ∈ X, ∏ i, R x i (y i)) = X.card * ((1:ℝ)/N)^n) ∧
      (∀ x, ∀ i ∈ S x, ∀ j, R x i j = 1/N) ∧
      (∀ x ∈ X, x ∉ Z → ∀ i ∉ S x, ∀ j, R x i j ≠ 0 → ∃ h, r h = x i+j) := by
  classical
  obtain ⟨p,pn,pt,_,pos,ent,tot,rows⟩ := USeq.chain X nx
  have law (i x) : USeq.Law (p i x) := ⟨pn i x,pt i x⟩
  obtain ⟨B,u,ok⟩ := USeq.prepare (N := N)
  have choice (i x) := ok _ (law i x)
  obtain ⟨r,Z,_,bz,good⟩ := USeq.shifts X (fun i x => u (p i x))
    (fun i x => (choice i x).1) (fun i x => (choice i x).2.1) nn big
  have dp : 0 < D := by omega
  obtain ⟨K,legal⟩ := USeq.drawKernel B u ok r dp
  have drawn (i x) := legal _ (law i x)
  let S := fun x : Fin n → ZMod N => univ.filter fun i => x i ∈ B (p i x)
  let R := fun x i => K (p i x) (x i)
  refine ⟨r,S,Z,R,bz,?_,fun x i => (drawn i x).1 (x i),?_,?_,?_⟩
  · unfold S
    rw [tot (fun _ => B)]
    calc
      _ ≤ ∑ x ∈ X, ∑ i, 16 * (∑ j, p i x j * Real.log (N * p i x j)) :=
        sum_le_sum fun x _ => sum_le_sum fun i _ => (choice i x).2.2.2
      _ = 16*(X.card * Real.log ((N:ℝ)^n/X.card)) := by
        simp only [← mul_sum,ent]
      _ ≤ 16*(X.card*((J:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _))
          (by norm_num)
      _ = _ := by push_cast; ring
  · intro y
    exact rows (fun i v j => K v j (y i)) (fun i x => (drawn i x).2.1 _)
  · intro x i hi j
    exact (drawn i x).2.2.1 _ (mem_filter.mp hi).2 j
  intro x hx hz i hi j nz
  have ng : x i ∉ B (p i x) := fun m => hi (mem_filter.mpr ⟨mem_univ _,m⟩)
  exact (drawn i x).2.2.2 (good x hx hz i) (x i) ng (pos i x hx) j nz
