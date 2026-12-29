import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412SkewSupportPartition

/-!
# carousel_support_equality

Topic: combinatorics   Node: d208f4517a7c

Provenance: helper lemma. Step toward canonical_carousel_unique_maximizer, OP-4571. Conjecture 3 of arXiv:2103.07047. Interval sum and Pascal differences adapted from op3412_binomial_support_count.

In an odd layer m at least five, a family of regular subtournaments meeting the sharp two-binomial bound contains every positive m-support. Every regular set of size m−2 has signed outsider majority count of absolute value at most one. Signs are +1 for a win, −1 for a loss and zero on the diagonal.
-/

namespace Cr

open Finset
variable {V : Type}

structure Skew (S : V → V → ℤ) : Prop where
  skew (i j : V) : S i j = - S j i
  unit (i j : V) : i ≠ j → S i j = 1 ∨ S i j = -1

variable {S : V → V → ℤ} {X : Finset V} {a b c u v z : V}

theorem Skew.diag (h : Skew S) (i : V) : S i i = 0 := by
  have := h.skew i i
  omega

noncomputable def realS (S : V → V → ℤ) (i j : V) : ℝ := (S i j : ℝ)

def d (S : V → V → ℤ) (X : Finset V) (y : V) : ℤ := ∑ i ∈ X, S i y

def Reg (S : V → V → ℤ) (X : Finset V) : Prop := ∀ i ∈ X, d S X i = 0

def H [Fintype V] (S : V → V → ℤ) (X : Finset V) : ℤ := ∑ y : V, Int.sign (d S X y)

def Gap (S : V → V → ℤ) (X : Finset V) (a b : V) : Prop :=
  a ∈ X ∧ b ∈ X ∧ S b a = 1 ∧ ∀ v ∈ X, v ≠ a → v ≠ b → S v a = - S v b

def Circle [DecidableEq V] (S : V → V → ℤ) (X : Finset V) : Prop :=
  ∃ f : ℕ → V, Function.Periodic f X.card ∧ (Finset.range X.card).image f = X ∧
    ∀ i, Gap S X (f i) (f (i+1))

def Dup (S : V → V → ℤ) (X : Finset V) (a u : V) : Prop :=
  a ∈ X ∧ u ∉ X ∧ ∀ b ∈ X, b ≠ a → S b u = S b a

theorem Skew.ne (h : Skew S) (he : S a b = 1) : a ≠ b :=
  fun hab => by subst b; rw [h.diag] at he; contradiction

theorem Skew.opp (h : Skew S) : Skew (-S) :=
  ⟨fun i j => by change - S i j = - - S j i; rw [h.skew i j],
    fun i j hij => by change - S i j = _ ∨ - S i j = _; rcases h.unit i j hij with e|e <;> omega⟩

theorem d_neg (S : V → V → ℤ) (X : Finset V) (v : V) : d (-S) X v = - d S X v := by
  simp [d]

theorem Reg.opp (h : Reg S X) : Reg (-S) X :=
  fun i hi => by rw [d_neg, h i hi, neg_zero]

theorem Gap.opp (h : Gap S X a b) (hs : Skew S) : Gap (-S) X b a :=
  ⟨h.2.1, h.1, by change - S a b = _; rw [hs.skew a b, h.2.2.1]; decide,
    fun v hv hvb hva => by change - S v b = - - S v a; rw [h.2.2.2 v hv hva hvb]; omega⟩

theorem Dup.opp (h : Dup S X a u) : Dup (-S) X a u :=
  ⟨h.1,h.2.1,fun v hv hva => congrArg Neg.neg (h.2.2 v hv hva)⟩

variable [DecidableEq V]

def changeAt (X : Finset V) (a u : V) : Finset V := insert u (X.erase a)

theorem d_erase (S : V → V → ℤ) (ha : a ∈ X) (z : V) :
    d S (X.erase a) z = d S X z - S a z := by
  unfold d
  rw [sum_erase_eq_sub ha]

theorem d_change (S : V → V → ℤ) (ha : a ∈ X) (hu : u ∉ X) (z : V) :
    d S (changeAt X a u) z = d S X z + S u z - S a z := by
  have hut : u ∉ X.erase a := fun h => hu (mem_of_mem_erase h)
  change (∑ i ∈ insert u (X.erase a), S i z) = _
  rw [sum_insert hut]
  change S u z + d S (X.erase a) z = _
  rw [d_erase S ha]
  ring

theorem card_change (ha : a ∈ X) (hu : u ∉ X) : (changeAt X a u).card = X.card := by
  unfold changeAt
  rw [card_insert_of_notMem (fun h => hu (mem_of_mem_erase h)), card_erase_add_one ha]

theorem change_back (ha : a ∈ X) (hu : u ∉ X) : changeAt (changeAt X a u) u a = X := by
  unfold changeAt
  rw [erase_insert (fun h => hu (mem_of_mem_erase h)), insert_erase ha]

theorem Dup.rev (h : Dup S X a u) : Dup S (changeAt X a u) u a := by
  refine ⟨mem_insert_self _ _, ?_, ?_⟩
  · have hau : a ≠ u := ne_of_mem_of_not_mem h.1 h.2.1
    simp [changeAt, hau]
  · intro v hv hvu
    obtain ⟨hne, hx⟩ := mem_erase.mp ((mem_insert.mp hv).resolve_left hvu)
    exact (h.2.2 v hx hne).symm

theorem Dup.delta (h : Dup S X a u) (hs : Skew S) (hr : Reg S X) : d S X u = S a u := by
  have e : d S (X.erase a) u = d S (X.erase a) a :=
    sum_congr rfl fun _ hv => h.2.2 _ (mem_of_mem_erase hv) (mem_erase.mp hv).1
  rw [d_erase S h.1, d_erase S h.1, hr a h.1, hs.diag] at e
  omega

theorem Dup.reg (h : Dup S X a u) (hs : Skew S) (hr : Reg S X) : Reg S (changeAt X a u) := by
  intro z hz
  rw [d_change S h.1 h.2.1]
  rcases mem_insert.mp hz with rfl | hz
  · rw [h.delta hs hr, hs.diag]; omega
  · obtain ⟨hne,hx⟩ := mem_erase.mp hz
    rw [hr z hx, hs.skew u z, hs.skew a z, h.2.2 z hx hne]; omega

theorem dup_of_change (hs : Skew S) (hr : Reg S X) (ha : a ∈ X) (hu : u ∉ X)
    (hr' : Reg S (changeAt X a u)) : Dup S X a u := by
  refine ⟨ha,hu,?_⟩
  intro z hz hza
  have e := hr' z (mem_insert_of_mem (mem_erase.mpr ⟨hza,hz⟩))
  rw [d_change S ha hu, hr z hz, hs.skew u z, hs.skew a z] at e
  omega

end Cr

/- The Pascal difference and interval lemmas below are adapted from
AFTD.Kb.Tcs.Op3412BinomialSupportCount. In odd degree the supports from
op3412_skew_support_partition partition all nonempty subsets directly.
Keeping the individual interval sums recovers the equality conditions. -/
namespace CrLoss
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

end CrLoss

open CrLoss

theorem carousel_support_equality {V : Type} [Fintype V] [DecidableEq V]
    {S : V → V → ℤ} (hs : Cr.Skew S) {m : ℕ} (hm : Odd m) (h5 : 5 ≤ m)
    (F : Finset (Finset V)) (hf : ∀ X ∈ F, X.card = m ∧ Cr.Reg S X)
    (he : F.card = ((Fintype.card V + m)/2).choose m +
      ((Fintype.card V + m - 1)/2).choose m) :
    (∀ X : Finset V, X.card = m → AltGame.Good (Cr.realS S) X → X ∈ F) ∧
    (∀ Y : Finset V, Y.card + 2 = m → Cr.Reg S Y → |Cr.H S Y| ≤ 1) := by
  classical
  have hm' : 1 ≤ m := by omega
  have hle (X : Finset V) : (if X ∈ F then (2 : ℤ) else 0) ≤ charge S m X := by
    by_cases hx : X ∈ F
    · obtain ⟨hc, hr⟩ := hf X hx
      have hn : X.Nonempty := Finset.card_pos.mp (by omega)
      have h := good_charge hs hm (X := X) ⟨_, kernel_one hs hn hr⟩
      simpa only [if_pos hx, if_pos hc] using h
    · rw [if_neg hx]
      exact charge_nonneg hs hm X
  have hsum : (∑ X : Finset V, if X ∈ F then (2 : ℤ) else 0) =
      ∑ X : Finset V, charge S m X := by
    rw [Fintype.sum_ite_mem F (fun _ => (2 : ℤ)), Finset.sum_const, nsmul_eq_mul,
      total_charge hs hm hm',
      pascal_zero m (Fintype.card V) hm', ← Nat.cast_add, ← he]
    ring
  have hzero (X : Finset V) (hx : X ∉ F) : charge S m X = 0 := by
    have h := (Finset.sum_eq_sum_iff_of_le (fun Y _ => hle Y)).mp hsum X (Finset.mem_univ X)
    rw [if_neg hx] at h
    exact h.symm
  constructor
  · intro X hc hg
    by_contra hx
    have h := good_charge hs hm hg
    rw [if_pos hc, hzero X hx] at h
    omega
  · intro Y hc hr
    have hy : Y ∉ F := fun h => by have := (hf Y h).1; omega
    have hn : Y.Nonempty := Finset.card_pos.mp (by omega)
    apply two_below hc
    rw [← regular_charge hs m hn hr, hzero Y hy]
