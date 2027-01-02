import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFlatRankTest
import AFTD.Kb.Tcs.UlamThreeRegularReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_flat_priority_grid

Topic: combinatorics   Node: 375fd39e7c36

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/unified-3959.md and the prefix test of channels-3959.md.

Under the signed order hypothesis USlim.Flat C K on a nonempty set B of permutations with n positive labels and anchors S, one integer prediction works for priority tests on independent uniform grids of any positive size q. The order is increasing priority on injections, whose complement has probability at most n²/q. Test by any function of priorities divided by q, bounded in absolute value by one and Lipschitz with constant M≥0 for the sum of absolute differences on U. If |U minus S|+l≤K with l positive and 401 C² M |U| at most both √l and half the density of B times √n, the mean signed scaled residual times the test, counted on injections giving a permutation of B and zero elsewhere, is at most 3C times the density of B.
-/

set_option maxHeartbeats 2000000

namespace UProbe
open UFans UBound USlim Finset
open scoped BigOperators
noncomputable section

variable {n q l C K : ℕ} [NeZero n] [NeZero q] [NeZero l] {S U : UBound.Pool n} {B F : UBound.Fam n}
abbrev Grid (n q : ℕ) := Fin n → Fin q
def priority (z : Grid n q) (i : Fin n) : ℝ := ((z i).val : ℝ) / q
def Sorted (w : Grid n q → UBound.Word n) :=
  ∀ z, Function.Injective z → ∀ i j, UBound.pos (w z) i < UBound.pos (w z) j ↔ z i < z j
def ok (z : Grid n q) : ℝ := by classical exact if Function.Injective z then 1 else 0
def density (B : UBound.Fam n) : ℝ := (B.card : ℝ) / Fintype.card (UBound.Word n)
lemma grid_dev (w : Grid n q → UBound.Word n) (hw : Sorted w) (i : Fin n) :
    (𝔼 z, ok z * |rank (w z) i - priority z i|) * Real.sqrt n ≤ 2 := by
  classical
  let g (a b : Fin q) : ℝ := if b < a then 1 else 0
  have hg (a b : Fin q) : 0 ≤ g a b ∧ g a b ≤ 1 := by
    unfold g
    split <;> norm_num
  have mean (a : Fin q) : (𝔼 b, g a b) = (a.val : ℝ) / q := by
    unfold g
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one, show univ.filter (fun b => b < a) = Iio a by ext; simp,
      Fin.card_Iio]
  -- Replacing letter i by a changes only one entry in the empirical fraction below a.
  have err (z : Grid n q) (a : Fin q) (hz : Function.Injective (Function.update z i a)) :
      |rank (w (Function.update z i a)) i - (𝔼 j, g a (z j))| ≤ (1:ℝ) / n := by
    rw [← rank_mean, ← expect_sub_distrib, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      sum_eq_single_of_mem i (mem_univ i)]
    · have self : test (w (Function.update z i a)) i i = 0 := by simp [test]
      rw [self, zero_sub, abs_div, abs_neg, abs_of_nonneg (hg a (z i)).1,
        abs_of_nonneg (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right (hg a (z i)).2 (Nat.cast_nonneg _)
    intro j _ ne
    apply sub_eq_zero.mpr
    simp only [test, hw _ hz j i, Function.update_of_ne ne, Function.update_self, g]
  let dev (z : Grid n q) := ok z * |rank (w z) i - priority z i|
  have point (z : Grid n q) (a : Fin q) :
      dev (Function.update z i a) ≤ (1:ℝ)/n + |(𝔼 j, g a (z j)) - (𝔼 b, g a b)| := by
    by_cases hz : Function.Injective (Function.update z i a)
    · have hp : priority (Function.update z i a) i = 𝔼 b, g a b := by
        rw [priority, Function.update_self, mean]
      have ho : ok (Function.update z i a) = 1 := by simp [ok, hz]
      unfold dev
      rw [ho, one_mul, hp]
      exact (abs_sub_le _ _ _).trans (add_le_add (err z a hz) le_rfl)
    have ho : ok (Function.update z i a) = 0 := by simp [ok, hz]
    unfold dev
    rw [ho, zero_mul]
    positivity
  have small : (1:ℝ)/n * Real.sqrt n ≤ 1 := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn, one_mul]
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ n from NeZero.pos n)))
  change (𝔼 z, dev z) * Real.sqrt n ≤ 2
  rw [← UFans.avupd i dev, expect_comm, expect_mul]
  refine expect_le univ_nonempty fun a _ => ?_
  calc
    _ ≤ (𝔼 z : Grid n q, ((1:ℝ)/n + |(𝔼 j, g a (z j)) - (𝔼 b, g a b)|)) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (expect_le_expect fun z _ => point z a) (Real.sqrt_nonneg _)
    _ ≤ 2 := by
      rw [expect_add_distrib, Fintype.expect_const, add_mul]
      exact (add_le_add small (probe_variance (g a) (hg a) n)).trans (by norm_num)

omit [NeZero n] in
private lemma grid_word_eq (a b : UBound.Word n)
    (h : ∀ i j, UBound.pos a i < UBound.pos a j ↔ UBound.pos b i < UBound.pos b j) :
    a = b := by
  have he (i : Fin n) : UBound.pos a i = UBound.pos b i := by
    rw [← UBound.count_preceding a i, ← UBound.count_preceding b i]
    exact congrArg Finset.card (filter_congr fun j _ => h j i)
  apply Equiv.ext
  intro i
  have e : a.symm (a i) = b.symm (a i) := Fin.ext (he (a i))
  apply b.symm.injective
  rw [← e, a.symm_apply_apply, b.symm_apply_apply]

omit [NeZero n] [NeZero q] in
lemma grid_dist (w : Grid n q → UBound.Word n) (hw : Sorted w) (g : UBound.Word n → ℝ) :
    (𝔼 z, ok z * g (w z)) = (𝔼 z : Grid n q, ok z) * (𝔼 x, g x) := by
  classical
  have relabel (σ : UBound.Word n) (z : Grid n q) (hz : Function.Injective z) :
      w (z ∘ σ.symm) = (w z).trans σ := by
    refine grid_word_eq _ _ fun i j => ?_
    exact (hw _ (hz.comp σ.symm.injective) i j).trans
      (hw z hz (σ.symm i) (σ.symm j)).symm
  have fixed (σ : UBound.Word n) :
      (𝔼 z, ok z * g ((w z).trans σ)) = 𝔼 z, ok z * g (w z) := by
    refine Fintype.expect_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin q))) _ _ fun z => ?_
    change ok z * g ((w z).trans σ) = ok (z ∘ σ.symm) * g (w (z ∘ σ.symm))
    by_cases hz : Function.Injective z
    · have hi : Function.Injective (z ∘ σ.symm) := hz.comp σ.symm.injective
      simp only [ok, if_pos hz, if_pos hi, relabel σ z hz]
    · have hi : ¬ Function.Injective (z ∘ σ.symm) := by
        intro h
        apply hz
        intro i j e
        apply σ.injective
        apply h
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using e
      simp only [ok, if_neg hz, if_neg hi, zero_mul]
  have orbit (u : UBound.Word n) : (𝔼 σ : UBound.Word n, g (u.trans σ)) = 𝔼 x, g x := by
    let e : UBound.Word n ≃ UBound.Word n :=
      { toFun := fun σ => u.trans σ
        invFun := fun σ => u.symm.trans σ
        left_inv := fun σ => by apply Equiv.ext; intro i; simp
        right_inv := fun σ => by apply Equiv.ext; intro i; simp }
    exact Fintype.expect_equiv e _ _ fun _ => rfl
  calc
    _ = 𝔼 σ : UBound.Word n, 𝔼 z, ok z * g ((w z).trans σ) := by
      simp only [fixed, Fintype.expect_const]
    _ = 𝔼 z : Grid n q, ok z * (𝔼 x, g x) := by
      rw [expect_comm]
      refine expect_congr rfl fun z _ => ?_
      rw [← mul_expect, orbit]
    _ = _ := by rw [expect_mul]


lemma miss_mass (n q : ℕ) [NeZero n] [NeZero q] :
    (1 - (𝔼 z : Grid n q, ok z)) * q ≤ (n:ℝ)^2 := by
  let coll (i j : Fin n) (z : Grid n q) : ℝ := if i ≠ j ∧ z i = z j then 1 else 0
  have cover (z : Grid n q) : 1 - ok z ≤ ∑ i, ∑ j, coll i j z := by
    have nn (i j : Fin n) : 0 ≤ coll i j z := by
      unfold coll
      split <;> norm_num
    by_cases hz : Function.Injective z
    · rw [ok, if_pos hz, sub_self]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j
    rw [ok, if_neg hz, sub_zero]
    unfold Function.Injective at hz
    push Not at hz
    obtain ⟨i, j, he, ne⟩ := hz
    calc
      (1:ℝ) = coll i j z := by simp [coll, he, ne]
      _ ≤ ∑ k, coll i k z := single_le_sum (fun k _ => nn i k) (mem_univ j)
      _ ≤ _ := single_le_sum (fun a _ => sum_nonneg fun k _ => nn a k) (mem_univ i)
  have pair (i j : Fin n) : (𝔼 z, coll i j z) * q ≤ 1 := by
    by_cases h : i = j
    · subst j
      simp [coll]
    rw [← UFans.avupd i (coll i j)]
    have one (z : Grid n q) :
        (𝔼 a, coll i j (Function.update z i a)) = (1:ℝ) / q := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      simp [coll, h, Function.update_of_ne (Ne.symm h)]
    simp only [one, Fintype.expect_const]
    exact (div_mul_cancel₀ (1:ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne q))).le
  calc
    _ = (𝔼 z : Grid n q, (1 - ok z)) * q := by rw [expect_sub_distrib, Fintype.expect_const]
    _ ≤ (𝔼 z : Grid n q, ∑ i, ∑ j, coll i j z) * q :=
      mul_le_mul_of_nonneg_right (expect_le_expect fun z _ => cover z) (Nat.cast_nonneg q)
    _ = ∑ i, ∑ j, (𝔼 z, coll i j z) * q := by simp only [expect_sum_comm, sum_mul]
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
    _ = _ := by simp [sq]

lemma has_word (n q : ℕ) [NeZero n] [NeZero q] : ∃ w : Grid n q → UBound.Word n, Sorted w := by
  refine ⟨fun z => Tuple.sort z, ?_⟩
  intro z hz i j
  have hs := (Tuple.monotone_sort z).strictMono_of_injective (hz.comp (Tuple.sort z).injective)
  simpa only [UBound.pos, Function.comp_apply, Equiv.apply_symm_apply, Fin.lt_def] using
    (hs.lt_iff_lt (a := (Tuple.sort z).symm i) (b := (Tuple.sort z).symm j)).symm

lemma rank_transfer {r : ℤ} (w : Grid n q → UBound.Word n) (hw : Sorted w)
    (g : (Fin n → ℝ) → ℝ)
    (ht : (∑ x ∈ B, UProbe.resid C F r x * g (UProbe.rank x)) ≤ 2*(C:ℝ)*B.card) :
    (𝔼 z, ok z * (if w z ∈ B then resid C F r (w z) * g (rank (w z)) else 0)) ≤
      2*(C:ℝ)*density B := by
  have m : (𝔼 z : Grid n q, ok z) ≤ 1 := by
    refine expect_le univ_nonempty fun z _ => ?_
    unfold ok
    split <;> norm_num
  have p : 0 ≤ (𝔼 z : Grid n q, ok z) := expect_nonneg fun z _ => by
    unfold ok
    split <;> norm_num
  rw [grid_dist w hw (fun x => if x ∈ B then resid C F r x * g (rank x) else 0)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ p)
    (mul_le_of_le_one_left (by unfold density; positivity) m)
  rw [density, ← mul_div_assoc, Fintype.expect_eq_sum_div_card, ← sum_filter,
    show (univ.filter (fun x => x ∈ B)) = B by ext; simp]
  exact div_le_div_of_nonneg_right ht (by positivity)

lemma priority_error {r : ℤ} {M : ℝ} (hm : 0 ≤ M)
    (hC : 0 < C) (hB : B.Nonempty) (h : law C K S B F r)
    (w : Grid n q → UBound.Word n) (hw : Sorted w)
    {g : (Fin n → ℝ) → ℝ} (hg : regular U M g)
    (he : 401*(C:ℝ)^3 * M * (U.card*2) ≤ ((C:ℝ)*density B) * Real.sqrt n) :
    (𝔼 z, ok z * (if w z ∈ B then resid C F r (w z) * g (priority z) else 0)) ≤
      (𝔼 z, ok z * (if w z ∈ B then resid C F r (w z) * g (rank (w z)) else 0)) +
        (C:ℝ)*density B := by
  let u := 401*(C:ℝ)^3 * M
  have up : 0 ≤ u := by unfold u; positivity
  have np (z : Grid n q) : 0 ≤ ok z := by unfold ok; split <;> norm_num
  let err (i : Fin n) (z : Grid n q) := ok z * |rank (w z) i - priority z i|
  have bound : u * (𝔼 z, ∑ i ∈ U, err i z) ≤ (C:ℝ)*density B := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr
      (show (0:ℝ) < n from Nat.cast_pos.mpr (NeZero.pos n)))
    rw [mul_assoc,expect_sum_comm,sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ up) he
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := U)
      (fun i _ => grid_dev w hw i)
  apply sub_le_iff_le_add'.mp
  refine le_trans ?_ bound
  rw [← expect_sub_distrib,mul_expect]
  refine expect_le_expect fun z _ => ?_
  by_cases hz : w z ∈ B
  · rw [if_pos hz, if_pos hz, ← mul_sub, ← mul_sub]
    unfold err
    rw [← mul_sum, mul_left_comm u]
    apply mul_le_mul_of_nonneg_left _ (np z)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    unfold u
    rw [mul_assoc (401*(C:ℝ)^3)]
    exact mul_le_mul (resid_bound hC hB h _) (hg.2 _ _) (abs_nonneg _) (by positivity)
  rw [if_neg hz, if_neg hz, sub_self]
  exact mul_nonneg up (sum_nonneg fun _ _ => mul_nonneg (np z) (abs_nonneg _))

end
end UProbe
open UProbe UBound USlim Finset
open scoped BigOperators

theorem ulam_flat_priority_grid {n q C K : ℕ} [NeZero n] [NeZero q]
    {S : UBound.Pool n} {B F : UBound.Fam n} (hc : 0 < C) (hB : B.Nonempty) (hh : USlim.Flat C K S B F) :
    (∃ w : UProbe.Grid n q → UBound.Word n, UProbe.Sorted w) ∧
    (1 - (𝔼 z : UProbe.Grid n q, UProbe.ok z)) * q ≤ (n:ℝ)^2 ∧
    ∃ r : ℤ, UProbe.law C K S B F r ∧
      ∀ (l : ℕ) [NeZero l] (U : UBound.Pool n), (U \ S).card + l ≤ K →
      ∀ M : ℝ, 0 ≤ M → (401:ℝ)*C^3 * M * U.card ≤ C * Real.sqrt l →
        401*(C:ℝ)^3 * M * (U.card*2) ≤ ((C:ℝ)*UProbe.density B) * Real.sqrt n →
      ∀ w : UProbe.Grid n q → UBound.Word n, UProbe.Sorted w →
      ∀ g : (Fin n → ℝ) → ℝ, UProbe.regular U M g →
        (𝔼 z, UProbe.ok z * (if w z ∈ B then
          UProbe.resid C F r (w z) * g (UProbe.priority z) else 0)) ≤
          3*(C:ℝ)*UProbe.density B := by
  obtain ⟨r,h,t⟩ := ulam_flat_rank_test hc hB hh
  refine ⟨UProbe.has_word n q,UProbe.miss_mass n q,r,h,?_⟩
  intro l _ U hs M hm hd he w hw g hg
  have a := UProbe.priority_error hm hc hB h w hw hg he
  have b := UProbe.rank_transfer w hw g (t l U hs M hm hd g hg)
  linarith only [a,b]
