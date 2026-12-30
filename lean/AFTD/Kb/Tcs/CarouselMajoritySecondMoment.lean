import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# carousel_majority_second_moment

Topic: combinatorics   Node: 174ec83eb911

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

For odd m at least five and any two families of regular sets at orders m and m−2, the sum of squared signed outsider majorities on the smaller family is bounded by its cardinality plus eight times the deficit of the larger family from the sharp two-binomial bound.
-/

namespace CrMoment
private def pascal_sum (p : ℕ) (z : ℤ) : ℤ :=
  (Nat.choose ((z + p) / 2).toNat p : ℤ) + (Nat.choose ((z + p - 1) / 2).toNat p : ℤ)

private def pascal_diff (m k : ℕ) (z : ℤ) : ℤ :=
  if k > m then 0 else
  if k = m then 2 else
    pascal_sum (m-k) z + (-1 : ℤ)^(m-k) * pascal_sum (m-k) (-z)

private theorem pascal_step (p : ℕ) (hp : 0 < p) (z : ℤ) :
    (Nat.choose ((z+2)/2).toNat (p+1) : ℤ) - Nat.choose (z/2).toNat (p+1) =
      Nat.choose (z/2).toNat p := by
  by_cases hz : 0 ≤ z
  · rw [show ((z+2)/2).toNat = (z/2).toNat+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    ring
  · rw [show ((z+2)/2).toNat = 0 by omega, show (z/2).toNat = 0 by omega]
    simp [Nat.choose_eq_zero_of_lt hp]

private theorem pascal_pair (p : ℕ) (hp : 0 < p) (z : ℤ) :
    pascal_sum (p+1) (z+1) - pascal_sum (p+1) (z-1) =
      pascal_sum p z := by
  unfold pascal_sum
  rw [Nat.cast_succ, show z+1+(p+1 : ℤ) = z+p+2 by ring,
    show z+(p : ℤ)+2-1 = z+p-1+2 by ring,
    show z-1+(p+1 : ℤ) = z+p by ring]
  linarith only [pascal_step p hp (z+p), pascal_step p hp (z+p-1)]

private theorem pascal_one (z : ℤ) :
    pascal_sum 1 z - pascal_sum 1 (-z) = z := by
  simp only [pascal_sum, Nat.choose_one_right, Nat.cast_one]
  omega

private theorem pascal_recur (m k : ℕ) (z : ℤ) :
    pascal_diff m (k+1) z = pascal_diff m k (z+1) - pascal_diff m k (z-1) := by
  rcases lt_trichotomy m k with h|rfl|h
  · simp [pascal_diff, show k+1 > m by omega, h]
  · simp [pascal_diff]
  by_cases he : k+1 = m
  · simp only [pascal_diff, if_neg (show ¬ k+1 > m by omega),
      if_pos he, if_neg (show ¬ k > m by omega), if_neg h.ne, show m-k = 1 by omega,
      pow_one, neg_one_mul, ← sub_eq_add_neg]
    rw [pascal_one, pascal_one]
    ring
  · let p := m-(k+1)
    have hp : 0 < p := by dsimp [p]; omega
    simp only [pascal_diff, if_neg (show ¬ k+1 > m by omega),
      if_neg he, if_neg (show ¬ k > m by omega), if_neg h.ne, show m-k = p+1 by omega,
      pow_succ, show -(z+1) = -z-1 by ring, show -(z-1) = -z+1 by ring]
    rw [← pascal_pair p hp z, ← pascal_pair p hp (-z)]
    ring

private theorem pascal_zero (m n : ℕ) (hm : 1 ≤ m) :
    pascal_diff m 0 n = (((n + m) / 2).choose m : ℤ) + ((n + m - 1) / 2).choose m := by
  have h₁ : ((-(n : ℤ) + m) / 2).toNat < m := by omega
  have h₂ : ((-(n : ℤ) + m - 1) / 2).toNat < m := by omega
  simp only [pascal_diff, Nat.not_lt_zero, if_false, if_neg (show 0 ≠ m by omega),
    Nat.sub_zero, pascal_sum, Nat.choose_eq_zero_of_lt h₁,
    Nat.choose_eq_zero_of_lt h₂, Nat.cast_zero, add_zero, mul_zero]
  rw [show ((n + (m : ℤ)) / 2).toNat = (n+m)/2 by omega,
    show ((n + (m : ℤ) - 1) / 2).toNat = (n+m-1)/2 by omega]

private theorem sign_zero (m : ℕ) (z : ℤ) (hm : 1 ≤ m) :
    pascal_diff m 0 (-z) = (-1 : ℤ) ^ m * pascal_diff m 0 z := by
  simp only [pascal_diff, Nat.not_lt_zero, if_false, if_neg (show 0 ≠ m by omega),
    Nat.sub_zero, neg_neg]
  rcases Nat.even_or_odd m with he|ho
  · rw [he.neg_one_pow]
    ring
  · rw [ho.neg_one_pow]
    ring

private theorem charge_bound (m k : ℕ) (z : ℤ) (h : Even m ↔ Even k) :
    (if k = m then (2 : ℤ) else 0) ≤ pascal_diff m k z := by
  unfold pascal_diff
  split
  · rw [if_neg (by omega)]
  split
  · exact le_rfl
  · have he : Even (m-k) := by
      simp only [Nat.even_iff] at h ⊢
      omega
    rw [he.neg_one_pow]
    unfold pascal_sum
    positivity

private theorem diff_powerset {ι : Type} [DecidableEq ι]
    (m k : ℕ) (z : ℤ) (S : Finset ι) :
    (∑ T ∈ S.powerset, pascal_diff m (k + T.card) (z + T.card)) =
      pascal_diff m k (z + 2 * S.card) := by
  induction S using Finset.induction_on generalizing z with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    calc
      _ = ∑ T ∈ S.powerset, pascal_diff m (k + T.card) (z + 2 + T.card) := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        have hat : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one,
          ← Nat.add_assoc k T.card 1, pascal_recur,
          show z + ((T.card : ℤ) + 1) + 1 = z + 2 + T.card by ring,
          show z + ((T.card : ℤ) + 1) - 1 = z + T.card by ring]
        omega
      _ = _ := by
        rw [ih (z + 2), Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        congr 1
        ring

private theorem interval_sum {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (X Z : Finset ι) (hx : X ⊆ Z) :
    (∑ Y : Finset ι, if X ⊆ Y ∧ Y ⊆ Z then
      pascal_diff m Y.card ((Y.card : ℤ) - Fintype.card ι) else 0) =
      pascal_diff m X.card (2 * (Z.card : ℤ) - X.card - Fintype.card ι) := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ T ∈ (Z \ X).powerset, pascal_diff m (X.card + T.card)
          ((X.card : ℤ) - Fintype.card ι + T.card) := by
      refine Finset.sum_bij' (fun Y _ => Y \ X) (fun T _ => X ∪ T) ?_ ?_ ?_ ?_ ?_
      · intro Y hY
        exact Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hY).2.2 (Finset.Subset.refl _))
      · intro T hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
          Finset.union_subset hx ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)⟩
      · intro Y hY
        exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hY).2.1
      · intro T hT
        exact Finset.union_sdiff_cancel_left
          (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT))
      · intro Y hY
        have hxy : X ⊆ Y := (Finset.mem_filter.mp hY).2.1
        have hcard := Finset.card_le_card hxy
        rw [Finset.card_sdiff_of_subset hxy, Nat.add_sub_of_le hcard,
          Nat.cast_sub hcard]
        congr 1
        ring
    _ = _ := by
      rw [diff_powerset, Finset.card_sdiff_of_subset hx, Nat.cast_sub (Finset.card_le_card hx)]
      congr 1
      ring

private theorem two_below {m k : ℕ} (hk : k + 2 = m) (z : ℤ)
    (hz : pascal_diff m k z = 0) : |z| ≤ 1 := by
  rw [pascal_diff, if_neg (by omega : ¬ k > m), if_neg (by omega : k ≠ m),
    show m - k = 2 by omega, show (-1 : ℤ)^2 = 1 by norm_num, one_mul] at hz
  have hn (x : ℤ) : 0 ≤ pascal_sum 2 x := by
    unfold pascal_sum
    positivity
  have hs (x : ℤ) (hx : pascal_sum 2 x ≤ 0) : x ≤ 1 := by
    by_contra! h
    have hp : 0 < (Nat.choose ((x + (↑(2 : ℕ) : ℤ)) / 2).toNat 2 : ℤ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    unfold pascal_sum at hx
    exact (not_lt_of_ge hx) (add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _))
  have hl := hs (-z) (by linarith only [hz, hn z])
  have hr := hs z (by linarith only [hz, hn (-z)])
  exact abs_le.mpr ⟨by omega, hr⟩

open Finset AltGame
variable {V : Type} [Fintype V] [DecidableEq V] {S : V → V → ℤ}

omit [Fintype V] [DecidableEq V] in
private theorem real_skew (hs : Cr.Skew S) (i j : V) :
    Cr.realS S i j = - Cr.realS S j i := by
  simp only [Cr.realS, hs.skew i j, Int.cast_neg]

omit [Fintype V] [DecidableEq V] in
private theorem real_unit (hs : Cr.Skew S) (i j : V) (hij : i ≠ j) :
    Cr.realS S i j = 1 ∨ Cr.realS S i j = -1 := by
  rcases hs.unit i j hij with h|h <;> simp [Cr.realS, h]

private noncomputable def charge (S : V → V → ℤ) (m : ℕ) (X : Finset V) : ℤ := by
  classical
  exact ∑ Y : Finset V, if Fits (Cr.realS S) X Y then
    pascal_diff m Y.card ((Y.card : ℤ) - Fintype.card V) else 0

private theorem total_charge (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) (hm' : 1 ≤ m) :
    (∑ X : Finset V, charge S m X) = 2 * pascal_diff m 0 (Fintype.card V) := by
  classical
  let v (Y : Finset V) := pascal_diff m Y.card ((Y.card : ℤ) - Fintype.card V)
  have hall : (∑ Y, v Y) = pascal_diff m 0 (Fintype.card V) := by
    have h := interval_sum m (∅ : Finset V) Finset.univ (Finset.empty_subset _)
    simpa [v, two_mul] using h
  have hpoint (Y : Finset V) :
      (∑ X : Finset V, if Fits (Cr.realS S) X Y then v Y else 0) =
        v Y + (if Y = ∅ then pascal_diff m 0 (Fintype.card V) else 0) := by
    by_cases hy : Y = ∅
    · subst Y
      have hv : v ∅ = (-1 : ℤ)^m * pascal_diff m 0 (Fintype.card V) := by
        simpa [v] using sign_zero m (Fintype.card V) hm'
      have hempty (X : Finset V) : ¬ Fits (Cr.realS S) X ∅ := by
        intro h
        obtain ⟨i, hi⟩ := (vec_spec h.1).1
        exact Finset.notMem_empty i (h.2.1 hi)
      simp [hempty, hv, hm.neg_one_pow]
    · obtain ⟨X, hr, huniq⟩ := op3412_skew_support_partition
        (real_skew hs) (real_unit hs) Y (Finset.nonempty_iff_ne_empty.mpr hy)
      rw [Finset.sum_eq_single_of_mem X (Finset.mem_univ X)]
      · rw [if_pos hr, if_neg hy, add_zero]
      · intro Z _ hz
        exact if_neg (fun h => hz (huniq Z h))
  unfold charge
  rw [Finset.sum_comm]
  change (∑ Y : Finset V, ∑ X : Finset V,
    if Fits (Cr.realS S) X Y then v Y else 0) = _
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, hall]
  simp [two_mul]

private theorem kernel_charge (hs : Cr.Skew S) (m : ℕ) {X : Finset V} {w : V → ℝ}
    (hw : Kernel (Cr.realS S) X w) (Z : Finset V)
    (hZ : ∀ i, i ∈ Z ↔ (∑ j ∈ X, Cr.realS S i j * w j) ≤ 0) :
    charge S m X = pascal_diff m X.card (2 * (Z.card : ℤ) - X.card - Fintype.card V) := by
  classical
  have hx : X ⊆ Z := fun i hi => (hZ i).mpr (hw.2.2 i hi).le
  have hfit (Y : Finset V) : Fits (Cr.realS S) X Y ↔ X ⊆ Y ∧ Y ⊆ Z := by
    constructor
    · intro h
      refine ⟨h.2.1, fun i hi => (hZ i).mpr ?_⟩
      exact AltGame.transfer_to (real_skew hs) (real_unit hs) (vec_spec h.1) hw i (h.2.2 i hi)
    · rintro ⟨hxy, hyz⟩
      exact ⟨⟨w, hw⟩, hxy, fun i hi =>
        AltGame.transfer (real_skew hs) (real_unit hs) hw i ((hZ i).mp (hyz hi))⟩
  unfold charge
  simp_rw [hfit]
  exact interval_sum m X Z hx

private theorem good_charge (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) {X : Finset V}
    (hg : Good (Cr.realS S) X) :
    (if X.card = m then (2 : ℤ) else 0) ≤ charge S m X := by
  classical
  have hpar : Even m ↔ Even X.card :=
    iff_of_false (Nat.not_even_iff_odd.mpr hm) (AltGame.odd (real_skew hs) (real_unit hs) hg)
  obtain ⟨w, hw⟩ := hg
  let Z := Finset.univ.filter (fun i => (∑ j ∈ X, Cr.realS S i j * w j) ≤ 0)
  rw [kernel_charge hs m hw Z (by intro i; simp [Z])]
  exact charge_bound m X.card _ hpar

private theorem charge_nonneg (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) (X : Finset V) :
    0 ≤ charge S m X := by
  classical
  by_cases hg : Good (Cr.realS S) X
  · refine le_trans ?_ (good_charge hs hm hg)
    split <;> positivity
  · have hnone (Y : Finset V) : ¬ Fits (Cr.realS S) X Y := fun h => hg h.1
    simp [charge, hnone]

omit [Fintype V] [DecidableEq V] in
private theorem row_one (hs : Cr.Skew S) (X : Finset V) (i : V) :
    (∑ j ∈ X, Cr.realS S i j * 1) = -(Cr.d S X i : ℝ) := by
  simp only [mul_one, Cr.d, Int.cast_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => real_skew hs i j)

omit [Fintype V] [DecidableEq V] in
private theorem kernel_one (hs : Cr.Skew S) {X : Finset V} (hx : X.Nonempty)
    (hr : Cr.Reg S X) : Kernel (Cr.realS S) X (fun _ => 1) := by
  refine ⟨hx, fun _ _ => one_pos, fun i hi => ?_⟩
  rw [row_one hs, hr i hi, Int.cast_zero, neg_zero]

private theorem regular_charge (hs : Cr.Skew S) (m : ℕ) {X : Finset V} (hx : X.Nonempty)
    (hr : Cr.Reg S X) : charge S m X = pascal_diff m X.card (Cr.H S X) := by
  classical
  have hw := kernel_one hs hx hr
  let Z := Finset.univ.filter (fun i => 0 ≤ Cr.d S X i)
  have hZ (i : V) : i ∈ Z ↔ (∑ j ∈ X, Cr.realS S i j * 1) ≤ 0 := by
    rw [row_one hs]
    simp [Z]
  have hval (i : V) : Int.sign (Cr.d S X i) =
      2 * (if i ∈ Z then (1 : ℤ) else 0) - (if i ∈ X then (1 : ℤ) else 0) - 1 := by
    by_cases hi : i ∈ X
    · norm_num [Z, hi, hr i hi]
    · have hn : Cr.d S X i ≠ 0 := by
        intro h
        apply AltGame.strict (real_skew hs) (real_unit hs) hw hi
        rw [row_one hs, h, Int.cast_zero, neg_zero]
      rcases lt_or_gt_of_ne hn with h|h
      · norm_num [Z, hi, not_le.mpr h, Int.sign_eq_neg_one_of_neg h]
      · norm_num [Z, hi, h.le, Int.sign_eq_one_of_pos h]
  have hsum : Cr.H S X = 2 * (Z.card : ℤ) - X.card - Fintype.card V := by
    unfold Cr.H
    simp_rw [hval]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [hsum]
  exact kernel_charge hs m hw Z hZ

private theorem quadratic {m r : ℕ} (h : r+2 = m) (z : ℤ) :
    z^2 ≤ 4 * pascal_diff m r z + 1 := by
  rw [pascal_diff, if_neg (by omega : ¬ r > m), if_neg (by omega : r ≠ m),
    show m-r = 2 by omega, show (-1 : ℤ)^2 = 1 by norm_num, one_mul]
  have twice (a : ℕ) : 2 * (a.choose 2 : ℤ) = (a : ℤ) * (a-1 : ℤ) := by
    cases a with
    | zero => norm_num
    | succ b =>
      have e := Nat.add_one_mul_choose_eq b 1
      rw [Nat.choose_one_right] at e
      have t : ((b : ℤ)+1) * b = ((b+1).choose 2 : ℤ) * 2 := by exact_mod_cast e
      rw [Nat.cast_succ, add_sub_cancel_right, mul_comm 2, t]
  have aux (x : ℤ) (hx : 0 ≤ x) : x^2 ≤ 4 * pascal_sum 2 x + 1 := by
    unfold pascal_sum
    norm_num only [Nat.cast_ofNat]
    have ha := twice ((x+2)/2).toNat
    have hb := twice ((x+2-1)/2).toNat
    have e : (((x+2)/2).toNat : ℤ) + ((x+2-1)/2).toNat = x+1 := by omega
    nlinarith [congrArg (fun v : ℤ => v^2) e,
      sq_nonneg ((((x+2)/2).toNat : ℤ) - ((x+2-1)/2).toNat)]
  have nn (x : ℤ) : 0 ≤ pascal_sum 2 x := by unfold pascal_sum; positivity
  rcases le_total 0 z with hz|hz
  · linarith [aux z hz, nn (-z)]
  · linarith [aux (-z) (by omega), nn z]

theorem moment {V : Type} [Fintype V] [DecidableEq V] {S : V → V → ℤ} (hs : Cr.Skew S)
    {m : ℕ} (hm : Odd m) (hb : 5 ≤ m) (F J : Finset (Finset V))
    (hf : ∀ X ∈ F, X.card = m ∧ Cr.Reg S X)
    (hj : ∀ X ∈ J, X.card + 2 = m ∧ Cr.Reg S X) :
    (∑ X ∈ J, Cr.H S X ^ 2) ≤ (J.card : ℤ) +
      8 * ((((Fintype.card V + m)/2).choose m : ℤ) +
        ((Fintype.card V + m - 1)/2).choose m - F.card) := by
  classical
  have point (X : Finset V) :
      (if X ∈ J then Cr.H S X ^ 2 - 1 else 0) +
        (if X ∈ F then (8 : ℤ) else 0) ≤ 4 * charge S m X := by
    by_cases j : X ∈ J
    · obtain ⟨hc,hr⟩ := hj X j
      have f : X ∉ F := fun h => by have := (hf X h).1; omega
      rw [if_pos j, if_neg f, regular_charge hs m (card_pos.mp (by omega)) hr]
      linarith [quadratic hc (Cr.H S X)]
    rw [if_neg j, zero_add]
    by_cases f : X ∈ F
    · obtain ⟨hc,hr⟩ := hf X f
      have h := good_charge hs hm (X := X) ⟨_,kernel_one hs (card_pos.mp (by omega)) hr⟩
      rw [if_pos hc] at h
      rw [if_pos f]
      omega
    rw [if_neg f]
    linarith [charge_nonneg hs hm X]
  have q := sum_le_sum (s := univ) (fun X _ => point X)
  rw [sum_add_distrib, Fintype.sum_ite_mem J (fun X => Cr.H S X ^ 2 - 1),
    Fintype.sum_ite_mem F (fun _ => (8 : ℤ)), sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, total_charge hs hm (by omega),
    pascal_zero m (Fintype.card V) (by omega)] at q
  linarith

theorem positive_le {V : Type} [Fintype V] [DecidableEq V] {S : V → V → ℤ}
    (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) (hp : 1 ≤ m) (F : Finset (Finset V))
    (hf : ∀ X ∈ F, X.card = m ∧ AltGame.Good (Cr.realS S) X) :
    F.card ≤ Cr.B m (Fintype.card V) := by
  classical
  have pt (X : Finset V) :
      (if X ∈ F then (2:ℤ) else 0) ≤ charge S m X := by
    by_cases h : X ∈ F
    · obtain ⟨hc,g⟩ := hf X h
      simpa only [if_pos h,if_pos hc] using good_charge hs hm g
    rw [if_neg h]
    exact charge_nonneg hs hm X
  have q := sum_le_sum (s := univ) fun X _ => pt X
  rw [Fintype.sum_ite_mem F (fun _ => (2:ℤ)),sum_const,nsmul_eq_mul,
    total_charge hs hm hp,pascal_zero m (Fintype.card V) hp] at q
  unfold Cr.B
  omega

end CrMoment

theorem carousel_majority_second_moment {V : Type} [Fintype V] [DecidableEq V]
    {S : V → V → ℤ} (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) (hb : 5 ≤ m)
    (F J : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = m ∧ Cr.Reg S X)
    (hj : ∀ X ∈ J, X.card + 2 = m ∧ Cr.Reg S X) :
    (∑ X ∈ J, Cr.H S X ^ 2) ≤ (J.card : ℤ) +
      8 * ((Cr.B m (Fintype.card V) : ℤ) - F.card) := by
  simpa only [Cr.B,Nat.cast_add] using CrMoment.moment hs hm hb F J hf hj
