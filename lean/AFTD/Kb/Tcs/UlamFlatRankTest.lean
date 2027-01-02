import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeRegularReduction
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTraceFourth
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_flat_rank_test

Topic: combinatorics   Node: 2491636a190b

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/unified-3959.md. This uses only order tests with a predetermined set of additional labels.

In a nonempty set of permutations on n positive labels assume the scaled signed order test USlim.Flat C K on anchors S with C positive. One integer prediction r works for all the following tests with total signed residual at most 2C times the set size. Apply any function bounded in absolute value by one and Lipschitz with constant M≥0 in the sum of absolute differences on U, to the positions divided by n, starting positions at zero. Require a positive sample size l with |U minus S|+l≤K and 401 C³ M |U|≤ C√l.
-/

set_option maxHeartbeats 1800000
namespace UProbe
open UFans UBound USlim Finset
open scoped BigOperators
noncomputable section
variable {n C K l : ℕ} [NeZero n] [NeZero l] {S B₀ : UBound.Pool n} {B F : UBound.Fam n}

def resid (C : ℕ) (F : UBound.Fam n) (r : ℤ) (x : UBound.Word n) : ℝ := (USlim.value C F x - r : ℤ)
def law (C K : ℕ) (S : UBound.Pool n) (B F : UBound.Fam n) (r : ℤ) : Prop :=
  ∀ T : UBound.Pool n, T.card ≤ K → ∀ w : UBound.Word n → ℤ, USlim.sees (S ∪ T) w →
    (∀ x, |w x| ≤ 1) → (∑ x ∈ B, (USlim.value C F x - r)*w x) ≤ (C:ℤ)*B.card

def rank (x : UBound.Word n) (i : Fin n) : ℝ := (UBound.pos x i : ℝ) / n
def test (x : UBound.Word n) (i j : Fin n) : ℝ :=
  if UBound.pos x j < UBound.pos x i then 1 else 0
def emp (p : Fin l → Fin n) (x : UBound.Word n) (i : Fin n) := 𝔼 j, test x i (p j)

def regular (U : UBound.Pool n) (M : ℝ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ z, |g z| ≤ 1) ∧ ∀ z z', |g z - g z'| ≤ M * ∑ i ∈ U, |z i - z' i|
lemma probe_variance {A : Type} [Fintype A] [Nonempty A] (g : A → ℝ)
    (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) (l : ℕ) [NeZero l] :
    (𝔼 p : Fin l → A, |(𝔼 i, g (p i)) - (𝔼 a, g a)|) * Real.sqrt l ≤ 1 := by
  let μ := 𝔼 a, g a
  let u := fun a => g a - μ
  let v := fun p : Fin l → A => 𝔼 i, u (p i)
  have hμ : 0 ≤ μ := expect_nonneg fun a _ => (hg a).1
  have hμ' : μ ≤ 1 := expect_le univ_nonempty fun a _ => (hg a).2
  have hu : (𝔼 a, u a) = 0 := by
    simp only [u, expect_sub_distrib, Fintype.expect_const, μ, sub_self]
  have bound (a : A) : u a ^ 2 ≤ 1 := by
    have h : |u a| ≤ 1 := by
      unfold u
      exact abs_le.mpr ⟨by linarith only [hμ', (hg a).1], by linarith only [hμ, (hg a).2]⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have cross (i j : Fin l) (ne : j ≠ i) :
      (𝔼 p : Fin l → A, u (p i) * u (p j)) = 0 := by
    rw [← UFans.avupd i (fun p : Fin l → A => u (p i) * u (p j))]
    simp only [Function.update_self, Function.update_of_ne ne, ← expect_mul, hu, zero_mul,
      Fintype.expect_const]
  have expand (p : Fin l → A) :
      v p ^ 2 * (l : ℝ) = 𝔼 i, ∑ j, u (p i) * u (p j) := by
    calc
      _ = v p * (∑ j, u (p j)) := by
        rw [← Fintype.card_mul_expect (fun j => u (p j)), Fintype.card_fin]
        unfold v
        ring
      _ = _ := by
        unfold v
        rw [expect_mul]
        simp only [mul_sum]
  have second : (𝔼 p, v p ^ 2) * (l : ℝ) ≤ 1 := by
    rw [expect_mul]
    simp_rw [expand]
    rw [expect_comm]
    refine expect_le univ_nonempty fun i _ => ?_
    rw [expect_sum_comm, sum_eq_single_of_mem i (mem_univ i)]
    · refine expect_le univ_nonempty fun p _ => ?_
      rw [← sq]
      exact bound _
    exact fun j _ ne => cross i j ne
  have hj := UFans.jensen (fun p => |v p|)
  simp only [sq_abs] at hj
  have h : (𝔼 p, |v p|) * Real.sqrt l ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow]
    exact (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)).trans second
  simpa only [v, u, μ, expect_sub_distrib, Fintype.expect_const] using h


omit [NeZero n] in
lemma rank_mean (x : UBound.Word n) (i : Fin n) : (𝔼 j, test x i j) = rank x i := by
  unfold test rank
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one, UBound.count_preceding]

omit [NeZero n] in
lemma resid_bound {r : ℤ} (hc : 0 < C) (hB : B.Nonempty) (h : law C K S B F r)
    (x : UBound.Word n) : |resid C F r x| ≤ (401:ℝ)*C^3 := by
  have bounds (y : UBound.Word n) : 0 ≤ USlim.value C F y ∧ USlim.value C F y ≤ 200*(C:ℤ)^3 := by
    unfold USlim.value USlim.scale
    split
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩
  have hp : 0 < (B.card : ℤ) := by exact_mod_cast card_pos.mpr hB
  have lo : -r ≤ (C:ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ∑ _y ∈ B, -r := by rw [sum_const, nsmul_eq_mul]; exact mul_comm _ _
      _ ≤ ∑ y ∈ B, (USlim.value C F y - r) * 1 := by
        refine sum_le_sum fun y _ => ?_
        linarith only [(bounds y).1]
      _ ≤ _ := h ∅ (by simp) (fun _ => 1) (fun _ _ _ => rfl) (fun _ => by norm_num)
  have hi : r - 200*(C:ℤ)^3 ≤ (C:ℤ) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ∑ _y ∈ B, (r - 200*(C:ℤ)^3) := by rw [sum_const, nsmul_eq_mul]; exact mul_comm _ _
      _ ≤ ∑ y ∈ B, (USlim.value C F y - r) * (-1) := by
        refine sum_le_sum fun y _ => ?_
        linarith only [(bounds y).2]
      _ ≤ _ := h ∅ (by simp) (fun _ => -1) (fun _ _ _ => rfl) (fun _ => by norm_num)
  have hc1 : (1:ℤ) ≤ C := by exact_mod_cast (show 1 ≤ C from hc)
  have hc3 : (C:ℤ) ≤ (C:ℤ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hc1 (show 1 ≤ (3:ℕ) by decide)
  have hb : |USlim.value C F x - r| ≤ 401*(C:ℤ)^3 := by
    rw [abs_le]
    constructor
    · linarith only [(bounds x).1, hi, hc1, hc3]
    · linarith only [(bounds x).2, lo, hc1, hc3]
  rw [resid, ← Int.cast_abs]
  exact_mod_cast hb

lemma compare_real {r : ℤ} (h : law C K S B F r) {T : UBound.Pool n} (ht : T.card ≤ K)
    (v : UBound.Word n → ℝ) (same : ∀ a b, UBound.Same a b (S ∪ T) → v a = v b)
    (hv : ∀ a, |v a| ≤ 1) :
    (∑ x ∈ B, resid C F r x * v x) ≤ (C : ℝ) * B.card := by
  classical
  let R := fun q : ℝ => ∑ x ∈ B.filter (fun x => v x = q), resid C F r x
  let s := fun q : ℝ => if 0 ≤ R q then (1 : ℤ) else -1
  have byFiber (g : ℝ → ℝ) :
      (∑ x ∈ B, resid C F r x * g (v x)) = ∑ q ∈ B.image v, R q * g q := by
    have maps : ∀ x ∈ B, v x ∈ B.image v := fun x hx => mem_image_of_mem v hx
    rw [← sum_fiberwise_of_maps_to (g := v) maps]
    refine sum_congr rfl fun q _ => ?_
    unfold R
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  have obs : USlim.sees (S ∪ T) (fun x => s (v x)) :=
    fun a b hab => congrArg s (same a b hab)
  have unit (x : UBound.Word n) : |s (v x)| ≤ 1 := by
    unfold s
    split <;> norm_num
  have bound := (Int.cast_le (R := ℝ)).mpr (h T ht _ obs unit)
  calc
    _ = ∑ q ∈ B.image v, R q * q := byFiber (fun q => q)
    _ ≤ ∑ q ∈ B.image v, R q * (s q : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨x, _, rfl⟩ := mem_image.mp hq
      have hx := abs_le.mp (hv x)
      by_cases hr : 0 ≤ R (v x)
      · simp only [s, if_pos hr, Int.cast_one]
        exact mul_le_mul_of_nonneg_left hx.2 hr
      · simp only [s, if_neg hr, Int.cast_neg, Int.cast_one]
        exact mul_le_mul_of_nonpos_left hx.1 (lt_of_not_ge hr).le
    _ = ∑ x ∈ B, resid C F r x * (s (v x) : ℝ) := (byFiber (fun q => (s q : ℝ))).symm
    _ ≤ _ := by
      simpa only [resid, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using bound

lemma compare_probe {r : ℤ} (h : law C K S B F r) {U : UBound.Pool n} (hs : (U \ S).card + l ≤ K)
    {M : ℝ} {g : (Fin n → ℝ) → ℝ} (hg : regular U M g) (p : Fin l → Fin n) :
    (∑ x ∈ B, resid C F r x * g (emp p x)) ≤ (C:ℝ)*B.card := by
  let T := (U \ S) ∪ univ.image p
  have th : T.card ≤ K := by
    have b : (univ.image p).card ≤ l := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans ((Nat.add_le_add_left b _).trans hs)
  refine compare_real h th (fun x => g (emp p x)) ?_ (fun x => hg.1 _)
  intro x y xy
  have e (i : Fin n) (hi : i ∈ U) : emp p x i = emp p y i := by
    have z : i ∈ S ∪ T := by
      by_cases h' : i ∈ S
      · exact mem_union_left _ h'
      exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,h'⟩))
    refine expect_congr rfl fun j _ => ?_
    have t : p j ∈ S ∪ T := mem_union_right _
      (mem_union_right _ (mem_image_of_mem p (mem_univ j)))
    simp only [test, xy (p j) t i z]
  have w := hg.2 (emp p x) (emp p y)
  rw [sum_eq_zero (fun i hi => by rw [e i hi, sub_self, abs_zero]), mul_zero] at w
  exact sub_eq_zero.mp (abs_nonpos_iff.mp w)
lemma mean_error (l : ℕ) [NeZero l] (x : UBound.Word n) (U : UBound.Pool n) :
    (𝔼 p : Fin l → Fin n, ∑ i ∈ U, |rank x i - emp p x i|) * Real.sqrt l ≤ U.card := by
  rw [expect_sum_comm, sum_mul]
  refine le_trans (b := ∑ _i ∈ U, (1:ℝ)) (sum_le_sum fun i _ => ?_) (by simp)
  simp_rw [abs_sub_comm (rank x i), ← rank_mean,emp]
  exact probe_variance (test x i) (fun j => by unfold test; split <;> norm_num) l

lemma compare_error {r : ℤ} (hc : 0 < C) (hB : B.Nonempty) (h : law C K S B F r)
    {U : UBound.Pool n} {M : ℝ} (hm : 0 ≤ M) {g : (Fin n → ℝ) → ℝ} (hg : regular U M g)
    (hd : (401:ℝ)*C^3 * M * U.card ≤ C * Real.sqrt l) (x : UBound.Word n) :
    resid C F r x * g (rank x) ≤
      (𝔼 p : Fin l → Fin n, resid C F r x * g (emp p x)) + C := by
  have d (p : Fin l → Fin n) :
      resid C F r x * g (rank x) - resid C F r x * g (emp p x) ≤
        (401:ℝ)*C^3 * M * ∑ i ∈ U, |rank x i - emp p x i| := by
    rw [← mul_sub, mul_assoc ((401:ℝ)*C^3)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (resid_bound hc hB h x) (hg.2 _ _) (abs_nonneg _) (by positivity)
  have a := Finset.expect_le_expect (s := univ) fun p _ => d p
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,← mul_expect] at a
  apply sub_le_iff_le_add'.mp
  rw [← mul_expect]
  refine a.trans ?_
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (show (0:ℝ) < l from Nat.cast_pos.mpr (NeZero.pos l)))
  rw [mul_assoc ((401:ℝ)*C^3 * M)]
  exact le_trans (mul_le_mul_of_nonneg_left (mean_error l x U) (by positivity)) hd

end
end UProbe
open scoped BigOperators
open UBound USlim UProbe Finset

theorem ulam_flat_rank_test {n C K : ℕ} [NeZero n] {S : UBound.Pool n} {B F : UBound.Fam n}
    (hc : 0 < C) (hB : B.Nonempty) (hh : USlim.Flat C K S B F) :
    ∃ r : ℤ, UProbe.law C K S B F r ∧
      ∀ (l : ℕ) [NeZero l] (U : UBound.Pool n), (U \ S).card + l ≤ K →
      ∀ M : ℝ, 0 ≤ M → (401:ℝ)*C^3 * M * U.card ≤ C * Real.sqrt l →
      ∀ g : (Fin n → ℝ) → ℝ, UProbe.regular U M g →
      (∑ x ∈ B, UProbe.resid C F r x * g (UProbe.rank x)) ≤ 2*(C:ℝ)*B.card := by
  obtain ⟨r,h⟩ := hh
  refine ⟨r,h,?_⟩
  intro l _ U hs M hm hd g hg
  have b : (𝔼 p : Fin l → Fin n, ∑ x ∈ B, UProbe.resid C F r x * g (UProbe.emp p x)) ≤ (C:ℝ)*B.card :=
    expect_le univ_nonempty fun p _ => compare_probe h hs hg p
  have a := sum_le_sum (s := B) fun x hx => UProbe.compare_error hc hB h hm hg hd x
  rw [sum_add_distrib, ← expect_sum_comm, sum_const, nsmul_eq_mul] at a
  linarith only [a,b]
