import AFTD.Prelude

/-!
# prefix_two_sparse_fractional_two_rows

Topic: combinatorics   Node: 866cbc11c1bb

Provenance: helper lemma. OP-4561, IN-2865. The two-row rounding step in prefix_two_sparse_star_fractional_extension. The dimension argument keeps at most two unfixed terms in any prefix when moving on to later ones.

Given two real weight sequences a,b of equal finite length, with each absolute entry at most one half, and a real sequence x of the same length with entries in [−1,1], there is a common sequence of signs s in {−1,1} such that every prefix sum of (s−x)a and every prefix sum of (s−x)b has absolute value at most two.
-/

open Finset

private noncomputable def pg_float_live {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter fun i => |x i| < 1

private def pg_float_prefix (n k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => i.val < k

-- Three or more columns of a two-row matrix admit a nonzero relation.
private theorem pg_float_relation {n : ℕ} (a b : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : 2 < S.card) :
    ∃ v : Fin n → ℝ, (∑ i ∈ S, v i * a i) = 0 ∧ (∑ i ∈ S, v i * b i) = 0 ∧
      ∃ j ∈ S, v j ≠ 0 := by
  have hd : ¬ LinearIndepOn ℝ (fun i => (a i, b i)) (S : Set (Fin n)) := by
    intro hl
    change LinearIndependent ℝ (fun i : ↥S => (a i, b i)) at hl
    have hc : S.card ≤ 2 := by
      simpa [Module.finrank_prod] using hl.fintype_card_le_finrank
    exact hS.not_ge hc
  obtain ⟨v, h, j, hj, hvj⟩ := not_linearIndepOn_finset_iff.mp hd
  refine ⟨v, ?_, ?_, j, hj, hvj⟩
  · simpa [Prod.fst_sum, Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst h
  · simpa [Prod.snd_sum, Prod.smul_mk, smul_eq_mul] using congrArg Prod.snd h

-- The first positive time at which an interior coordinate hits either endpoint.
private noncomputable def pg_float_time (x v : ℝ) : ℝ :=
  if 0 < v then (1 - x) / v else (-1 - x) / v

private theorem pg_float_hit (x v : ℝ) (hx : |x| < 1) (hv : v ≠ 0) :
    0 < pg_float_time x v ∧ |x + pg_float_time x v * v| = 1 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ pg_float_time x v → |x + t * v| ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
  unfold pg_float_time
  by_cases hp : 0 < v
  · rw [if_pos hp]
    refine ⟨div_pos (sub_pos.mpr hhi) hp, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hv, show x + (1 - x) = 1 by ring, abs_one]
    · intro t ht ht'
      have h₁ := mul_nonneg ht hp.le
      have h₂ := mul_le_mul_of_nonneg_right ht' hp.le
      rw [div_mul_cancel₀ _ hv] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hn : v < 0 := lt_of_le_of_ne (le_of_not_gt hp) hv
    rw [if_neg hp]
    refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hlo) hn, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ hv, show x + (-1 - x) = -1 by ring, abs_neg, abs_one]
    · intro t ht ht'
      have h₁ := mul_nonpos_of_nonneg_of_nonpos ht hn.le
      have h₂ := mul_le_mul_of_nonpos_right ht' hn.le
      rw [div_mul_cancel₀ _ hv] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩

-- Move the coefficients in S up to the earliest hit, fixing at least one
-- coordinate while preserving both weighted sums on every superset of S.
private theorem pg_float_move {n : ℕ} (a b x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (S : Finset (Fin n)) (hS : 2 < S.card) (hlive : S ⊆ pg_float_live x) :
    ∃ y : Fin n → ℝ, (∀ i, |y i| ≤ 1) ∧
      (∀ i, i ∉ pg_float_live x → y i = x i) ∧
      (pg_float_live y).card < (pg_float_live x).card ∧
      ∀ P : Finset (Fin n), S ⊆ P →
        (∑ i ∈ P, (y i - x i) * a i) = 0 ∧
        (∑ i ∈ P, (y i - x i) * b i) = 0 := by
  obtain ⟨v, hva, hvb, j, hj, hvj⟩ := pg_float_relation a b S hS
  let T := S.filter fun i => v i ≠ 0
  let u := fun i => pg_float_time (x i) (v i)
  have hT : T.Nonempty := ⟨j, mem_filter.mpr ⟨hj, hvj⟩⟩
  obtain ⟨r, hr, hmin⟩ := T.exists_min_image u hT
  have hit (i) (hi : i ∈ T) : 0 < u i ∧ |x i + u i * v i| = 1 ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ u i → |x i + t * v i| ≤ 1 := by
    obtain ⟨hiS, hi0⟩ := mem_filter.mp hi
    exact pg_float_hit _ _ (mem_filter.mp (hlive hiS)).2 hi0
  let y := fun i => if i ∈ S then x i + u r * v i else x i
  have hout (i) (hi : i ∉ S) : y i = x i := if_neg hi
  have hfix (i) (hi : i ∉ pg_float_live x) : y i = x i :=
    hout i fun h => hi (hlive h)
  have hy (i) : |y i| ≤ 1 := by
    by_cases hi : i ∈ S
    · dsimp only [y]
      rw [if_pos hi]
      by_cases hv : v i = 0
      · simpa [hv] using hx i
      · have hiT : i ∈ T := mem_filter.mpr ⟨hi, hv⟩
        exact (hit i hiT).2.2 _ (hit r hr).1.le (hmin i hiT)
    · rw [hout i hi]
      exact hx i
  have hsub : pg_float_live y ⊆ pg_float_live x := by
    intro i hi
    by_contra hi'
    have hlt : |y i| < 1 := (mem_filter.mp hi).2
    rw [hfix i hi'] at hlt
    exact hi' (mem_filter.mpr ⟨mem_univ i, hlt⟩)
  have hrS : r ∈ S := (mem_filter.mp hr).1
  have hfreeze : r ∉ pg_float_live y := by
    intro hr'
    have hlt : |y r| < 1 := (mem_filter.mp hr').2
    have he : y r = x r + u r * v r := if_pos hrS
    rw [he, (hit r hr).2.1] at hlt
    exact lt_irrefl _ hlt
  have hcard := card_lt_card ((ssubset_iff_of_subset hsub).mpr
    ⟨r, hlive hrS, hfreeze⟩)
  refine ⟨y, hy, hfix, hcard, ?_⟩
  intro P hP
  have keep (c : Fin n → ℝ) (hc : (∑ i ∈ S, v i * c i) = 0) :
      (∑ i ∈ P, (y i - x i) * c i) = 0 := by
    calc
      _ = ∑ i ∈ S, (y i - x i) * c i := by
        symm
        refine sum_subset hP ?_
        intro i _ hi
        rw [hout i hi, sub_self, zero_mul]
      _ = u r * ∑ i ∈ S, v i * c i := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        have he : y i = x i + u r * v i := if_pos hi
        rw [he]
        ring
      _ = 0 := by rw [hc, mul_zero]
  exact ⟨keep a hva, keep b hvb⟩

-- On an earlier prefix only two original coefficients could change at all.
private theorem pg_float_short {n : ℕ} (x s c : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hs : ∀ i, |s i| = 1)
    (hfix : ∀ i, i ∉ pg_float_live x → s i = x i) (hc : ∀ i, |c i| ≤ 1/2)
    (P : Finset (Fin n)) (hP : (P ∩ pg_float_live x).card ≤ 2) :
    |∑ i ∈ P, (s i - x i) * c i| ≤ 2 := by
  have he : (∑ i ∈ P, (s i - x i) * c i) =
      ∑ i ∈ P ∩ pg_float_live x, (s i - x i) * c i := by
    symm
    refine sum_subset inter_subset_left ?_
    intro i hi hi'
    have hn : i ∉ pg_float_live x := fun h => hi' (mem_inter.mpr ⟨hi, h⟩)
    rw [hfix i hn, sub_self, zero_mul]
  rw [he]
  calc
    _ ≤ ∑ i ∈ P ∩ pg_float_live x, |(s i - x i) * c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ P ∩ pg_float_live x, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro i _
      have hd : |s i - x i| ≤ 2 := by
        rw [sub_eq_add_neg]
        apply (abs_add_le _ _).trans
        rw [hs i, abs_neg]
        linarith only [hx i]
      rw [abs_mul]
      exact (mul_le_mul hd (hc i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = ((P ∩ pg_float_live x).card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast hP

private theorem pg_float_same_sum {n : ℕ} (s x y c : Fin n → ℝ)
    (P : Finset (Fin n)) (h : (∑ i ∈ P, (y i - x i) * c i) = 0) :
    (∑ i ∈ P, (s i - x i) * c i) = ∑ i ∈ P, (s i - y i) * c i := by
  calc
    _ = (∑ i ∈ P, (s i - y i) * c i) + ∑ i ∈ P, (y i - x i) * c i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by rw [h, add_zero]

private theorem pg_float_aux {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1/2) (hb : ∀ i, |b i| ≤ 1/2) (m : ℕ) :
    ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) → (pg_float_live x).card = m →
      ∃ s : Fin n → ℝ, (∀ i, |s i| = 1) ∧
        (∀ i, i ∉ pg_float_live x → s i = x i) ∧
        ∀ k : ℕ, |∑ i ∈ pg_float_prefix n k, (s i - x i) * a i| ≤ 2 ∧
          |∑ i ∈ pg_float_prefix n k, (s i - x i) * b i| ≤ 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx hm
    by_cases hcut : ∃ k : ℕ, 2 < (pg_float_prefix n k ∩ pg_float_live x).card
    · let k := Nat.find hcut
      let S := pg_float_prefix n k ∩ pg_float_live x
      have hS : 2 < S.card := Nat.find_spec hcut
      obtain ⟨y, hy, hkeep, hlt, hzero⟩ :=
        pg_float_move a b x hx S hS inter_subset_right
      obtain ⟨s, hs, hys, hbound⟩ :=
        ih (pg_float_live y).card (lt_of_lt_of_eq hlt hm) y hy rfl
      have hfix (i) (hi : i ∉ pg_float_live x) : s i = x i := by
        have hi' : i ∉ pg_float_live y := by
          intro hiy
          have hz : |y i| < 1 := (mem_filter.mp hiy).2
          rw [hkeep i hi] at hz
          exact hi (mem_filter.mpr ⟨mem_univ i, hz⟩)
        exact (hys i hi').trans (hkeep i hi)
      refine ⟨s, hs, hfix, ?_⟩
      intro l
      rcases lt_or_ge l k with hl | hl
      · have hshort : (pg_float_prefix n l ∩ pg_float_live x).card ≤ 2 :=
          le_of_not_gt (Nat.find_min hcut hl)
        exact ⟨pg_float_short x s a hx hs hfix ha _ hshort,
          pg_float_short x s b hx hs hfix hb _ hshort⟩
      · have hsub : S ⊆ pg_float_prefix n l := by
          intro i hi
          have hik : i.val < k := (mem_filter.mp (mem_inter.mp hi).1).2
          exact mem_filter.mpr ⟨mem_univ i, lt_of_lt_of_le hik hl⟩
        obtain ⟨hza, hzb⟩ := hzero _ hsub
        rw [pg_float_same_sum s x y a _ hza, pg_float_same_sum s x y b _ hzb]
        exact hbound l
    · let s := fun i => if i ∈ pg_float_live x then (1 : ℝ) else x i
      have hfix (i) (hi : i ∉ pg_float_live x) : s i = x i := if_neg hi
      have hs (i) : |s i| = 1 := by
        by_cases hi : i ∈ pg_float_live x
        · simp [s, hi]
        · rw [hfix i hi]
          exact le_antisymm (hx i) (le_of_not_gt fun h =>
            hi (mem_filter.mpr ⟨mem_univ i, h⟩))
      refine ⟨s, hs, hfix, ?_⟩
      intro k
      have hshort : (pg_float_prefix n k ∩ pg_float_live x).card ≤ 2 :=
        le_of_not_gt fun h => hcut ⟨k, h⟩
      exact ⟨pg_float_short x s a hx hs hfix ha _ hshort,
        pg_float_short x s b hx hs hfix hb _ hshort⟩

theorem prefix_two_sparse_fractional_two_rows {n : ℕ} (a b x : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1/2) (hb : ∀ i, |b i| ≤ 1/2) (hx : ∀ i, |x i| ≤ 1) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ k : ℕ, |∑ i ∈ univ.filter (fun i : Fin n => i.val < k), (s i - x i) * a i| ≤ 2 ∧
        |∑ i ∈ univ.filter (fun i : Fin n => i.val < k), (s i - x i) * b i| ≤ 2 := by
  obtain ⟨s, hs, _, hbound⟩ := pg_float_aux a b ha hb _ x hx rfl
  refine ⟨s, ?_, hbound⟩
  intro i
  have he := hs i
  rcases le_total 0 (s i) with h | h
  · rw [abs_of_nonneg h] at he
    exact Or.inl he
  · rw [abs_of_nonpos h] at he
    exact Or.inr (by linarith only [he])
