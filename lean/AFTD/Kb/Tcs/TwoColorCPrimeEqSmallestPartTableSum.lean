import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorCPrime
import AFTD.Kb.Tcs.TwoColorCSet
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_c_prime_eq_smallest_part_table_sum

Topic: combinatorics   Node: 601937458f45

Provenance: helper lemma. Helper for not_signed_positivity_two_color_partitions (negation of OP-3286's main statement; thread RT-5).

For m ≥ 1 the signed two-colour count C'(k, m, n) is the sum, over the odd s with s·m ≤ n (the smallest part), of the table value tc_T2 k m n s: the coefficient of x^(n − s·m) in the product of the blue series ∏_{odd i ≥ s} 1/(1 − x^i) · ∏_{even i ≥ s + 2k − 1} (1 − x^i) and the green series ∏_{odd i ≥ s} 1/(1 − x^i) · ∏_{even i ≥ s} (1 − x^i), computed by a list table (helpers tc_F, tc_H).
-/

open PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

/-- local character: parts must satisfy `A`, even parts must satisfy `E` and occur once (sign -1) -/
def tc_char (A E : ℕ → Prop) [DecidablePred A] [DecidablePred E] (i c : ℕ) : ℤ :=
  if ¬ A i then 0 else if Even i then (if E i ∧ c = 1 then -1 else 0) else 1

theorem tc_char_prod (A E : ℕ → Prop) [DecidablePred A] [DecidablePred E] (M : Multiset ℕ) :
    ∏ i ∈ M.toFinset, tc_char A E i (M.count i) =
      if (∀ x ∈ M, A x) ∧ (∀ x ∈ M, Even x → E x) ∧ (M.filter Even).Nodup
      then (-1 : ℤ) ^ (M.filter Even).card else 0 := by
  classical
  split_ifs with h
  · obtain ⟨hA, hE, hN⟩ := h
    have hcount : ∀ i ∈ M.toFinset, Even i → M.count i = 1 := by
      intro i hi he
      have h1 : (M.filter Even).count i ≤ 1 := Multiset.nodup_iff_count_le_one.mp hN i
      rw [Multiset.count_filter_of_pos he] at h1
      have h2 : 0 < M.count i := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
      omega
    have hfac : ∀ i ∈ M.toFinset, tc_char A E i (M.count i) = if Even i then (-1 : ℤ) else 1 := by
      intro i hi
      have hm := Multiset.mem_toFinset.mp hi
      unfold tc_char
      rw [if_neg (not_not.mpr (hA i hm))]
      by_cases he : Even i
      · rw [if_pos he, if_pos he, if_pos ⟨hE i hm he, hcount i hi he⟩]
      · rw [if_neg he, if_neg he]
    rw [Finset.prod_congr rfl hfac, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [← Multiset.toFinset_card_of_nodup hN, Multiset.toFinset_filter]
  · apply Finset.prod_eq_zero_iff.mpr
    by_cases hA : ∀ x ∈ M, A x
    · by_cases hE : ∀ x ∈ M, Even x → E x
      · have hN : ¬ (M.filter Even).Nodup := fun hN => h ⟨hA, hE, hN⟩
        rw [Multiset.nodup_iff_count_le_one] at hN
        push_neg at hN
        obtain ⟨x, hx⟩ := hN
        have hxm : x ∈ M.filter Even := Multiset.count_pos.mp (by omega)
        have he : Even x := (Multiset.mem_filter.mp hxm).2
        have hxM : x ∈ M := (Multiset.mem_filter.mp hxm).1
        rw [Multiset.count_filter_of_pos he] at hx
        refine ⟨x, Multiset.mem_toFinset.mpr hxM, ?_⟩
        unfold tc_char
        rw [if_neg (not_not.mpr (hA x hxM)), if_pos he, if_neg (by omega)]
      · push_neg at hE
        obtain ⟨x, hxM, he, hx⟩ := hE
        refine ⟨x, Multiset.mem_toFinset.mpr hxM, ?_⟩
        unfold tc_char
        rw [if_neg (not_not.mpr (hA x hxM)), if_pos he, if_neg (fun hh => hx hh.1)]
    · push_neg at hA
      obtain ⟨x, hxM, hx⟩ := hA
      refine ⟨x, Multiset.mem_toFinset.mpr hxM, ?_⟩
      unfold tc_char
      rw [if_pos hx]

/-- sum over two-colour partitions as an iterated sum -/
theorem tc_sum_split (n : ℕ) (F : TwoColorPartition n → ℤ) :
    ∑ π : TwoColorPartition n, F π =
      ∑ nb : Fin (n + 1), ∑ b : Nat.Partition nb.val, ∑ g : Nat.Partition (n - nb.val), F ⟨nb, b, g⟩ := by
  let e : TwoColorPartition n ≃ (Σ nb : Fin (n + 1), Nat.Partition nb.val × Nat.Partition (n - nb.val)) :=
    { toFun := fun π => ⟨π.n_blue, π.blue, π.green⟩
      invFun := fun x => ⟨x.1, x.2.1, x.2.2⟩
      left_inv := fun π => by cases π; rfl
      right_inv := fun x => by rcases x with ⟨a, b, c⟩; rfl }
  rw [Fintype.sum_equiv e F (fun x => F ⟨x.1, x.2.1, x.2.2⟩) (fun π => by cases π; rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun nb _ => ?_)
  rw [Fintype.sum_prod_type]

theorem tc_prodB (k s : ℕ) (M : Multiset ℕ) :
    ∏ i ∈ M.toFinset, tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) i (M.count i) =
      if (∀ x ∈ M, s ≤ x) ∧ (∀ x ∈ M, Even x → s + 2 * k - 1 ≤ x) ∧ (M.filter Even).Nodup
      then (-1 : ℤ) ^ (M.filter Even).card else 0 :=
  tc_char_prod _ _ M

theorem tc_prodG (s : ℕ) (M : Multiset ℕ) :
    ∏ i ∈ M.toFinset, tc_char (fun i => s ≤ i) (fun _ => True) i (M.count i) =
      if (∀ x ∈ M, s ≤ x) ∧ (M.filter Even).Nodup
      then (-1 : ℤ) ^ (M.filter Even).card else 0 := by
  have := tc_char_prod (fun i => s ≤ i) (fun _ => True) M
  simpa using this

theorem tc_pointwise (k m n : ℕ) (hm : 1 ≤ m) (b g : Multiset ℕ) (hb : ∀ x ∈ b, x ≤ n)
    [Decidable (∃ s ∈ b.toFinset, Odd s ∧ m ≤ b.count s ∧ (∀ x ∈ b + g, s ≤ x) ∧
      (∀ x ∈ b, Even x → s + 2 * k - 1 ≤ x) ∧ (b.filter Even).Nodup ∧ (g.filter Even).Nodup)] :
    (if (∃ s ∈ b.toFinset, Odd s ∧ m ≤ b.count s ∧ (∀ x ∈ b + g, s ≤ x) ∧
        (∀ x ∈ b, Even x → s + 2 * k - 1 ≤ x) ∧ (b.filter Even).Nodup ∧ (g.filter Even).Nodup)
      then (-1 : ℤ) ^ ((b.filter Even).card + (g.filter Even).card) else 0) =
    ∑ s ∈ Finset.range (n + 1), if Odd s then
      (if m ≤ b.count s then
        ∏ i ∈ b.toFinset, tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) i (b.count i) else 0) *
      (∏ i ∈ g.toFinset, tc_char (fun i => s ≤ i) (fun _ => True) i (g.count i)) else 0 := by
  by_cases hC : ∃ s ∈ b.toFinset, Odd s ∧ m ≤ b.count s ∧ (∀ x ∈ b + g, s ≤ x) ∧
      (∀ x ∈ b, Even x → s + 2 * k - 1 ≤ x) ∧ (b.filter Even).Nodup ∧ (g.filter Even).Nodup
  · rw [if_pos hC]
    obtain ⟨s0, hs0, ho, hmc, hall, hev, hnb, hng⟩ := hC
    have hs0b : s0 ∈ b := Multiset.mem_toFinset.mp hs0
    rw [Finset.sum_eq_single s0]
    · rw [if_pos ho, if_pos hmc, tc_prodB, tc_prodG,
        if_pos ⟨fun x hx => hall x (Multiset.mem_add.mpr (Or.inl hx)), hev, hnb⟩,
        if_pos ⟨fun x hx => hall x (Multiset.mem_add.mpr (Or.inr hx)), hng⟩, pow_add]
    · intro s _ hne
      by_cases ho' : Odd s
      · rw [if_pos ho']
        by_cases hm' : m ≤ b.count s
        · rw [if_pos hm', tc_prodB]
          by_cases hB : (∀ x ∈ b, s ≤ x) ∧ (∀ x ∈ b, Even x → s + 2 * k - 1 ≤ x) ∧ (b.filter Even).Nodup
          · exfalso
            apply hne
            have hsb : s ∈ b := Multiset.count_pos.mp (by omega)
            have h1 := hB.1 s0 hs0b
            have h2 := hall s (Multiset.mem_add.mpr (Or.inl hsb))
            omega
          · rw [if_neg hB, zero_mul]
        · rw [if_neg hm', zero_mul]
      · rw [if_neg ho']
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      have := hb s0 hs0b
      omega
  · rw [if_neg hC]
    symm
    apply Finset.sum_eq_zero
    intro s _
    by_cases ho : Odd s
    · rw [if_pos ho]
      by_cases hm' : m ≤ b.count s
      · rw [if_pos hm', tc_prodB, tc_prodG]
        by_cases hB : (∀ x ∈ b, s ≤ x) ∧ (∀ x ∈ b, Even x → s + 2 * k - 1 ≤ x) ∧ (b.filter Even).Nodup
        · by_cases hG : (∀ x ∈ g, s ≤ x) ∧ (g.filter Even).Nodup
          · exfalso
            apply hC
            exact ⟨s, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), ho, hm',
              fun x hx => (Multiset.mem_add.mp hx).elim (hB.1 x) (hG.1 x), hB.2.1, hB.2.2, hG.2⟩
          · rw [if_neg hG, mul_zero]
        · rw [if_neg hB, zero_mul]
      · rw [if_neg hm', zero_mul]
    · rw [if_neg ho]

/-- the signed count as a sum over the smallest part of products of character sums -/
theorem tc_decomp (k m n : ℕ) (hm : 1 ≤ m) :
    two_color_c_prime k m n =
      ∑ s ∈ Finset.range (n + 1), if Odd s then
        ∑ nb : Fin (n + 1),
          (∑ b : Nat.Partition nb.val, if m ≤ b.parts.count s then
            ∏ i ∈ b.parts.toFinset, tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) i (b.parts.count i)
            else 0) *
          (∑ g : Nat.Partition (n - nb.val),
            ∏ i ∈ g.parts.toFinset, tc_char (fun i => s ≤ i) (fun _ => True) i (g.parts.count i))
      else 0 := by
  unfold two_color_c_prime two_color_c_set
  rw [Finset.sum_filter, tc_sum_split]
  symm
  calc _ = ∑ s ∈ Finset.range (n + 1), ∑ nb : Fin (n + 1), ∑ b : Nat.Partition nb.val,
            ∑ g : Nat.Partition (n - nb.val), (if Odd s then
              (if m ≤ b.parts.count s then
                ∏ i ∈ b.parts.toFinset, tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) i (b.parts.count i)
                else 0) *
              (∏ i ∈ g.parts.toFinset, tc_char (fun i => s ≤ i) (fun _ => True) i (g.parts.count i))
              else 0) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        by_cases ho : Odd s
        · rw [if_pos ho]
          refine Finset.sum_congr rfl (fun nb _ => ?_)
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun g _ => (if_pos ho).symm))
        · rw [if_neg ho]
          symm
          apply Finset.sum_eq_zero; intro nb _
          apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro g _
          exact if_neg ho
    _ = ∑ nb : Fin (n + 1), ∑ b : Nat.Partition nb.val, ∑ g : Nat.Partition (n - nb.val),
          ∑ s ∈ Finset.range (n + 1), (if Odd s then
              (if m ≤ b.parts.count s then
                ∏ i ∈ b.parts.toFinset, tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) i (b.parts.count i)
                else 0) *
              (∏ i ∈ g.parts.toFinset, tc_char (fun i => s ≤ i) (fun _ => True) i (g.parts.count i))
              else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun nb _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl (fun nb _ => Finset.sum_congr rfl (fun b _ =>
          Finset.sum_congr rfl (fun g _ => ?_)))
        exact (tc_pointwise k m n hm b.parts g.parts (fun x hx =>
          (Multiset.le_sum_of_mem hx).trans (by rw [b.parts_sum]; exact Nat.lt_succ_iff.mp nb.isLt))).symm


open PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

/-- coefficient `d` of the partition generating function only needs the factors of parts `≤ d` -/
theorem tc_gen_trunc (f : ℕ → ℕ → ℤ) (d : ℕ) :
    (genFun f).coeff d = (∏ i ∈ Finset.range d,
      ((1 : ℤ⟦X⟧) + ∑' j, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))).coeff d := by
  set f' : ℕ → ℕ → ℤ := fun i c => if i ≤ d then f i c else 0 with hf'
  have h1 : (genFun f).coeff d = (genFun f').coeff d := by
    rw [coeff_genFun, coeff_genFun]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    refine Finsupp.prod_congr (fun x hx => ?_)
    have hx' : x ∈ p.parts := by simpa using hx
    have : x ≤ d := (Multiset.le_sum_of_mem hx').trans (le_of_eq p.parts_sum)
    simp [hf', this]
  have h2 : genFun f' = ∏ i ∈ Finset.range d,
      ((1 : ℤ⟦X⟧) + ∑' j, f' (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) := by
    refine (hasProd_genFun f').unique (hasProd_prod_of_ne_finset_one (fun i hi => ?_))
    have : ¬ (i + 1 ≤ d) := by
      rw [Finset.mem_range] at hi; omega
    simp only [hf', if_neg this]
    rw [add_eq_left]
    exact (tsum_congr (fun j => zero_smul ℤ _)).trans tsum_zero
  rw [h1, h2]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have : i + 1 ≤ d := by
    rw [Finset.mem_range] at hi; omega
  simp [hf', this]

/-- coefficients of one factor -/
theorem tc_factor_coeff (f : ℕ → ℕ → ℤ) (i e : ℕ) :
    ((1 : ℤ⟦X⟧) + ∑' j, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff e =
      if e = 0 then 1 else if (i + 1) ∣ e then f (i + 1) (e / (i + 1)) else 0 := by
  have hmap := (summable_genFun_term f i).map_tsum (coeff e) (WithPiTopology.continuous_coeff ℤ e)
  rw [map_add]
  refine (congrArg (fun z => (coeff e) (1 : ℤ⟦X⟧) + z) hmap).trans ?_
  by_cases he : e = 0
  · subst he
    simp
  · rw [if_neg he]
    simp only [coeff_one, if_neg he, zero_add, map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hd : (i + 1) ∣ e
    · rw [if_pos hd]
      obtain ⟨c, rfl⟩ := hd
      have hc : c ≠ 0 := by rintro rfl; simp at he
      obtain ⟨c', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hc
      rw [tsum_eq_single c']
      · simp
      · intro j hj
        rw [if_neg]
        intro h
        apply hj
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) h
        omega
    · rw [if_neg hd]
      refine (tsum_congr (fun j => ?_)).trans tsum_zero
      exact if_neg (by rintro rfl; exact hd (Dvd.intro _ rfl))

/-- coefficient recursion over the largest allowed part -/
def tc_P (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, e => if e = 0 then 1 else 0
  | N + 1, e => ∑ c ∈ Finset.range (e / (N + 1) + 1),
      (if c = 0 then 1 else f (N + 1) c) * tc_P f N (e - c * (N + 1))

theorem tc_prod_coeff (f : ℕ → ℕ → ℤ) (N e : ℕ) :
    (∏ i ∈ Finset.range N,
      ((1 : ℤ⟦X⟧) + ∑' j, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))).coeff e =
      tc_P f N e := by
  induction N generalizing e with
  | zero => simp [tc_P, coeff_one]
  | succ N ih =>
    rw [Finset.prod_range_succ, mul_comm, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (coeff a) ((1 : ℤ⟦X⟧) + ∑' j, f (N + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((N + 1) * (j + 1))) *
          (coeff b) (∏ i ∈ Finset.range N,
            ((1 : ℤ⟦X⟧) + ∑' j, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))))) e]
    simp only [ih, tc_factor_coeff, tc_P]
    have hinj : ∀ a ∈ Finset.range (e / (N + 1) + 1), ∀ b ∈ Finset.range (e / (N + 1) + 1),
        a * (N + 1) = b * (N + 1) → a = b :=
      fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (Nat.succ_pos N) h
    have hsub : (Finset.range (e / (N + 1) + 1)).image (fun c => c * (N + 1)) ⊆
        Finset.range (e + 1) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hc ⊢
      have : c * (N + 1) ≤ e := (Nat.le_div_iff_mul_le (Nat.add_pos_right N Nat.one_pos)).mp (by omega)
      omega
    rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : c = 0
      · subst hc; simp
      · have h0 : c * (N + 1) ≠ 0 := Nat.mul_ne_zero hc (Nat.succ_ne_zero N)
        rw [if_neg h0, if_pos (Dvd.intro_left c rfl), if_neg hc, Nat.mul_div_cancel _ (Nat.succ_pos N)]
    · intro x hx hnot
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hnot (Finset.mem_image.mpr ⟨0, by simp, by simp⟩)
      have hnd : ¬ (N + 1) ∣ x := by
        rintro ⟨c, rfl⟩
        apply hnot
        refine Finset.mem_image.mpr ⟨c, ?_, mul_comm _ _⟩
        rw [Finset.mem_range] at hx ⊢
        have : c ≤ e / (N + 1) := (Nat.le_div_iff_mul_le (Nat.add_pos_right N Nat.one_pos)).mpr (by rw [mul_comm]; omega)
        omega
      rw [if_neg hx0, if_neg hnd, zero_mul]

/-- partition character sums by the recursion -/
theorem tc_partition_sum (f : ℕ → ℕ → ℤ) (d : ℕ) :
    ∑ p : Nat.Partition d, p.parts.toFinsupp.prod f = tc_P f d d := by
  rw [← coeff_genFun, tc_gen_trunc, tc_prod_coeff]

/-- blue character with the smallest part forbidden to occur `m` or more times -/
def tc_fB0 (k m s : ℕ) (i c : ℕ) : ℤ :=
  if i = s ∧ m ≤ c then 0 else tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) i c

/-- the signed count through the coefficient recursion -/
theorem tc_formula (k m n : ℕ) (hm : 1 ≤ m) :
    two_color_c_prime k m n =
      ∑ s ∈ Finset.range (n + 1), if Odd s then
        ∑ nb : Fin (n + 1),
          (tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) nb.val nb.val -
            tc_P (tc_fB0 k m s) nb.val nb.val) *
          tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) (n - nb.val) (n - nb.val)
      else 0 := by
  rw [tc_decomp k m n hm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases ho : Odd s
  · rw [if_pos ho, if_pos ho]
    refine Finset.sum_congr rfl (fun nb _ => ?_)
    congr 1
    · rw [← tc_partition_sum, ← tc_partition_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
      by_cases hmc : m ≤ b.parts.count s
      · rw [if_pos hmc]
        have hz : ∏ i ∈ b.parts.toFinset, tc_fB0 k m s i (b.parts.count i) = 0 :=
          Finset.prod_eq_zero (i := s)
            (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)))
            (by unfold tc_fB0; rw [if_pos ⟨rfl, hmc⟩])
        rw [hz, sub_zero]
      · rw [if_neg hmc]
        symm
        rw [sub_eq_zero]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        unfold tc_fB0
        rw [if_neg]
        rintro ⟨rfl, h2⟩
        exact hmc h2
    · rw [← tc_partition_sum]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  · rw [if_neg ho, if_neg ho]

theorem tc_P_stable (f : ℕ → ℕ → ℤ) (e N : ℕ) (h : e ≤ N) : tc_P f N e = tc_P f e e := by
  induction N with
  | zero =>
    have : e = 0 := by omega
    subst this; rfl
  | succ N ih =>
    by_cases he : e = N + 1
    · subst he; rfl
    · have hlt : e < N + 1 := by omega
      rw [← ih (by omega)]
      have hu : tc_P f (N + 1) e = ∑ c ∈ Finset.range (e / (N + 1) + 1),
          (if c = 0 then 1 else f (N + 1) c) * tc_P f N (e - c * (N + 1)) := rfl
      rw [hu, Nat.div_eq_of_lt hlt]
      simp

/-- one step of the list table -/
def tc_step (f : ℕ → ℕ → ℤ) (n N : ℕ) (old : List ℤ) : List ℤ :=
  (List.range (n + 1)).map (fun e => ((List.range (e / N + 1)).map
    (fun c => (if c = 0 then 1 else f N c) * old.getD (e - c * N) 0)).sum)

/-- list table of the coefficient recursion -/
def tc_L (f : ℕ → ℕ → ℤ) (n : ℕ) : ℕ → List ℤ
  | 0 => (List.range (n + 1)).map (fun e => if e = 0 then 1 else 0)
  | N + 1 => tc_step f n (N + 1) (tc_L f n N)

theorem tc_list_sum (F : ℕ → ℤ) (k : ℕ) :
    ((List.range k).map F).sum = ∑ c ∈ Finset.range k, F c := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem tc_L_get (f : ℕ → ℕ → ℤ) (n N e : ℕ) (he : e ≤ n) :
    (tc_L f n N).getD e 0 = tc_P f N e := by
  induction N generalizing e with
  | zero =>
    simp only [tc_L, tc_P]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  | succ N ih =>
    simp only [tc_L, tc_step]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [tc_list_sum]
    exact Finset.sum_congr rfl (fun c _ => by rw [ih _ (by omega)])

/-- no partition of `d < s * m` has `m` copies of `s` -/
theorem tc_blue_zero (k m s d : ℕ) (hs : 1 ≤ s) (h : d < s * m) :
    tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) d d - tc_P (tc_fB0 k m s) d d = 0 := by
  rw [← tc_partition_sum, ← tc_partition_sum, sub_eq_zero]
  refine Finset.sum_congr rfl (fun p _ => Finsupp.prod_congr (fun x hx => ?_))
  unfold tc_fB0
  rw [if_neg]
  rintro ⟨rfl, h2⟩
  rw [Multiset.toFinsupp_apply] at h2
  have h3 : p.parts.count x * x ≤ d := by
    have hsum := congrArg Multiset.sum (Multiset.filter_add_not (· = x) p.parts)
    rw [Multiset.sum_add, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    exact le_of_le_of_eq (Nat.le_add_right _ _) hsum
  have : x * m ≤ p.parts.count x * x := by rw [mul_comm]; exact Nat.mul_le_mul_right x h2
  omega

def tc_conv (a b c : List ℤ) (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map (fun nb => (a.getD nb 0 - b.getD nb 0) * c.getD (n - nb) 0)).sum

def tc_T (k m n s : ℕ) : ℤ :=
  tc_conv (tc_L (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) n n)
    (tc_L (tc_fB0 k m s) n n) (tc_L (tc_char (fun i => s ≤ i) (fun _ => True)) n n) n

theorem tc_T_eq (k m n s : ℕ) :
    tc_T k m n s = ∑ nb : Fin (n + 1),
          (tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) nb.val nb.val -
            tc_P (tc_fB0 k m s) nb.val nb.val) *
          tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) (n - nb.val) (n - nb.val) := by
  unfold tc_T tc_conv
  refine ((tc_list_sum _ _).trans (Fin.sum_univ_eq_sum_range _ (n + 1)).symm).trans
    (Finset.sum_congr rfl (fun nb _ => ?_))
  have hnb : nb.val ≤ n := Nat.lt_succ_iff.mp nb.isLt
  rw [tc_L_get _ _ _ _ hnb, tc_L_get _ _ _ _ hnb, tc_L_get _ _ _ _ (Nat.sub_le _ _),
    tc_P_stable _ _ n hnb, tc_P_stable (tc_fB0 k m s) _ n hnb, tc_P_stable _ _ n (Nat.sub_le n nb.val)]

def tc_valL (k m n : ℕ) : ℤ :=
  ((List.range (n + 1)).map (fun s => if s % 2 = 1 ∧ s * m ≤ n then tc_T k m n s else 0)).sum

theorem tc_eval (k m n : ℕ) (hm : 1 ≤ m) : two_color_c_prime k m n = tc_valL k m n := by
  rw [tc_formula k m n hm]
  unfold tc_valL
  rw [tc_list_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases ho : Odd s
  · have h1 : s % 2 = 1 := Nat.odd_iff.mp ho
    rw [if_pos ho]
    by_cases hle : s * m ≤ n
    · rw [if_pos ⟨h1, hle⟩, tc_T_eq]
    · rw [if_neg (fun h => hle h.2)]
      apply Finset.sum_eq_zero
      intro nb _
      rw [tc_blue_zero k m s nb.val (by omega) (by have := nb.isLt; omega), zero_mul]
  · rw [if_neg ho, if_neg (fun h => ho (Nat.odd_iff.mpr h.1))]

theorem tc_P_succ (f : ℕ → ℕ → ℤ) (N e : ℕ) : tc_P f (N + 1) e =
    ∑ c ∈ Finset.range (e / (N + 1) + 1), (if c = 0 then 1 else f (N + 1) c) * tc_P f N (e - c * (N + 1)) := rfl

theorem tc_P_trivial (f : ℕ → ℕ → ℤ) (N : ℕ) (h : ∀ i c, i ≤ N → 1 ≤ c → f i c = 0) (e : ℕ) :
    tc_P f N e = if e = 0 then 1 else 0 := by
  induction N generalizing e with
  | zero => rfl
  | succ N ih =>
    rw [tc_P_succ, Finset.sum_eq_single 0]
    · simp [ih (fun i c hi hc => h i c (by omega) hc)]
    · intro c _ hc
      rw [if_neg hc, h (N + 1) c le_rfl (by omega), zero_mul]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0

theorem tc_delta_sum (h : ℕ → ℤ) (s e : ℕ) (hs : 0 < s) :
    ∑ c ∈ Finset.range (e / s + 1), h c * (if e - c * s = 0 then 1 else 0) = if s ∣ e then h (e / s) else 0 := by
  by_cases hd : s ∣ e
  · rw [if_pos hd, Finset.sum_eq_single (e / s)]
    · rw [Nat.div_mul_cancel hd]; simp
    · intro c hc hne
      rw [if_neg, mul_zero]
      have hc' : c * s ≤ e := (Nat.le_div_iff_mul_le hs).1 (by have := Finset.mem_range.1 hc; omega)
      intro h0
      apply hne
      have h1 : c * s = e := by omega
      rw [← h1, Nat.mul_div_cancel _ hs]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h0
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro c hc
    rw [if_neg, mul_zero]
    have hc' : c * s ≤ e := (Nat.le_div_iff_mul_le hs).1 (by have := Finset.mem_range.1 hc; omega)
    intro h0
    exact hd (Dvd.intro c (by rw [mul_comm]; omega))

theorem tc_shift_lemma (k m s : ℕ) (hs : Odd s) (hm : 1 ≤ m) (N : ℕ) (hN : s ≤ N) : ∀ e : ℕ,
    tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) N e - tc_P (tc_fB0 k m s) N e =
      if s * m ≤ e then tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) N (e - s * m) else 0 := by
  have hs0 : 0 < s := hs.pos
  induction N, hN using Nat.le_induction with
  | base =>
    intro e
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hB : ∀ e, tc_P (tc_char (fun i => t + 1 ≤ i) (fun i => t + 1 + 2 * k - 1 ≤ i)) t e = if e = 0 then 1 else 0 :=
      tc_P_trivial _ t (fun i c hi _ => by unfold tc_char; rw [if_pos (by omega)])
    have h0 : ∀ e, tc_P (tc_fB0 k m (t + 1)) t e = if e = 0 then 1 else 0 :=
      tc_P_trivial _ t (fun i c hi _ => by unfold tc_fB0 tc_char; rw [if_neg (by omega), if_pos (by omega)])
    have hodd : ¬ Even (t + 1) := Nat.not_even_iff_odd.2 hs
    have gB : ∀ c, (if c = 0 then (1 : ℤ) else tc_char (fun i => t + 1 ≤ i) (fun i => t + 1 + 2 * k - 1 ≤ i) (t + 1) c) = 1 := by
      intro c
      by_cases hc : c = 0
      · rw [if_pos hc]
      · rw [if_neg hc]; unfold tc_char; rw [if_neg (by simp), if_neg hodd]
    have g0 : ∀ c, (if c = 0 then (1 : ℤ) else tc_fB0 k m (t + 1) (t + 1) c) = if m ≤ c then 0 else 1 := by
      intro c
      by_cases hc : c = 0
      · subst hc; rw [if_pos rfl, if_neg (by omega)]
      · rw [if_neg hc]; unfold tc_fB0 tc_char
        by_cases hmc : m ≤ c
        · rw [if_pos ⟨rfl, hmc⟩, if_pos hmc]
        · rw [if_neg (fun h => hmc h.2), if_neg hmc, if_neg (by simp), if_neg hodd]
    have hPB : ∀ e, tc_P (tc_char (fun i => t + 1 ≤ i) (fun i => t + 1 + 2 * k - 1 ≤ i)) (t + 1) e =
        if t + 1 ∣ e then 1 else 0 := by
      intro e
      rw [tc_P_succ]
      simp only [hB, gB]
      exact tc_delta_sum (fun _ => 1) (t + 1) e hs0
    have hP0 : ∀ e, tc_P (tc_fB0 k m (t + 1)) (t + 1) e =
        if t + 1 ∣ e then (if m ≤ e / (t + 1) then 0 else 1) else 0 := by
      intro e
      rw [tc_P_succ]
      simp only [h0, g0]
      exact tc_delta_sum (fun c => if m ≤ c then 0 else 1) (t + 1) e hs0
    rw [hPB, hP0, hPB]
    by_cases hd : t + 1 ∣ e
    · obtain ⟨q, rfl⟩ := hd
      rw [if_pos (Dvd.intro q rfl), if_pos (Dvd.intro q rfl), Nat.mul_div_cancel_left q hs0]
      by_cases hq : m ≤ q
      · rw [if_pos hq, if_pos (Nat.mul_le_mul_left _ hq), ← Nat.mul_sub, if_pos (Dvd.intro _ rfl)]
        norm_num
      · rw [if_neg hq, if_neg (by
          intro h2
          exact hq (Nat.le_of_mul_le_mul_left h2 hs0))]
        norm_num
    · rw [if_neg hd, if_neg hd]
      by_cases hle : (t + 1) * m ≤ e
      · rw [if_pos hle, if_neg (by
          intro h2
          apply hd
          have h3 := Nat.dvd_add h2 (Dvd.intro m rfl : t + 1 ∣ (t + 1) * m)
          rwa [Nat.sub_add_cancel hle] at h3)]
        norm_num
      · rw [if_neg hle]; norm_num
  | succ N hN ih =>
    intro e
    have hne : N + 1 ≠ s := by omega
    have hf : ∀ c, tc_fB0 k m s (N + 1) c = tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i) (N + 1) c := by
      intro c; unfold tc_fB0; rw [if_neg (fun h => hne h.1)]
    rw [tc_P_succ, tc_P_succ, ← Finset.sum_sub_distrib]
    simp only [hf, ← mul_sub, ih]
    by_cases hle : s * m ≤ e
    · rw [if_pos hle, tc_P_succ]
      have hsub : Finset.range ((e - s * m) / (N + 1) + 1) ⊆ Finset.range (e / (N + 1) + 1) := by
        intro c hc
        rw [Finset.mem_range] at hc ⊢
        have := Nat.div_le_div_right (c := N + 1) (Nat.sub_le e (s * m))
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun c hc => ?_)
        have hc' : c * (N + 1) ≤ e - s * m :=
          (Nat.le_div_iff_mul_le (by omega : 0 < N + 1)).1 (by have := Finset.mem_range.1 hc; omega)
        have hcond : s * m ≤ e - c * (N + 1) := by omega
        rw [if_pos hcond]
        congr 2
        omega
      · intro c hc hnc
        have hcond : ¬ s * m ≤ e - c * (N + 1) := by
          intro h2
          apply hnc
          rw [Finset.mem_range]
          have hcN : c * (N + 1) ≤ e :=
            (Nat.le_div_iff_mul_le (by omega : 0 < N + 1)).1 (by have := Finset.mem_range.1 hc; omega)
          have h5 : c * (N + 1) + s * m ≤ e := by omega
          have : c ≤ (e - s * m) / (N + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < N + 1)).2 (Nat.le_sub_of_add_le h5)
          omega
        rw [if_neg hcond, mul_zero]
    · rw [if_neg hle]
      apply Finset.sum_eq_zero
      intro c _
      have hcond : ¬ s * m ≤ e - c * (N + 1) := by omega
      rw [if_neg hcond, mul_zero]

/-- Horner evaluation of `∑_c g (j + c) • shift^(c M) old`, `d + 1` terms -/
def tc_H (g : ℕ → ℤ) (M : ℕ) (old : List ℤ) : ℕ → ℕ → List ℤ
  | 0, j => old.map (fun o => g j * o)
  | d + 1, j => List.zipWith (fun o h => g j * o + h) old (List.replicate M 0 ++ tc_H g M old d (j + 1))

theorem tc_H_length (g : ℕ → ℤ) (M : ℕ) (old : List ℤ) (d j : ℕ) : (tc_H g M old d j).length = old.length := by
  induction d generalizing j with
  | zero => simp [tc_H]
  | succ d ih => simp [tc_H, ih]

theorem tc_H_get (g : ℕ → ℤ) (M : ℕ) (old : List ℤ) (d : ℕ) : ∀ (j e : ℕ), e < old.length →
    (tc_H g M old d j).getD e 0 =
      ∑ c ∈ Finset.range (d + 1), g (j + c) * (if c * M ≤ e then old.getD (e - c * M) 0 else 0) := by
  induction d with
  | zero =>
    intro j e he
    rw [Finset.sum_range_one, List.getD_eq_getElem _ _ (by rw [tc_H_length]; exact he)]
    simp only [tc_H, List.getElem_map, add_zero, zero_mul, Nat.zero_le, if_true, Nat.sub_zero]
    rw [List.getD_eq_getElem _ _ he]
  | succ d ih =>
    intro j e he
    rw [List.getD_eq_getElem _ _ (by rw [tc_H_length]; exact he)]
    simp only [tc_H, List.getElem_zipWith]
    rw [Finset.sum_range_succ']
    simp only [add_zero, zero_mul, Nat.zero_le, if_true, Nat.sub_zero]
    rw [List.getD_eq_getElem old 0 he, add_comm]
    congr 1
    by_cases hM : e < M
    · rw [List.getElem_append_left (by simpa using hM)]
      simp only [List.getElem_replicate]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg (by rw [Nat.succ_mul]; omega), mul_zero]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      have h3 := ih (j + 1) (e - M) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [tc_H_length]; omega)] at h3
      rw [h3]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [show j + 1 + c = j + (c + 1) by omega]
      have h1 : (c + 1) * M = c * M + M := Nat.succ_mul c M
      by_cases h2 : c * M ≤ e - M
      · rw [if_pos h2, if_pos (by omega)]
        congr 2
        omega
      · rw [if_neg h2, if_neg (by omega)]

/-- fast list table of the coefficient recursion -/
def tc_F (f : ℕ → ℕ → ℤ) (dep : ℕ → ℕ) (n : ℕ) : ℕ → List ℤ
  | 0 => (List.range (n + 1)).map (fun e => if e = 0 then 1 else 0)
  | N + 1 => tc_H (fun c => if c = 0 then 1 else f (N + 1) c) (N + 1) (tc_F f dep n N) (dep (N + 1)) 0

theorem tc_F_length (f : ℕ → ℕ → ℤ) (dep : ℕ → ℕ) (n N : ℕ) : (tc_F f dep n N).length = n + 1 := by
  induction N with
  | zero => simp [tc_F]
  | succ N ih => simp only [tc_F]; rw [tc_H_length]; exact ih

theorem tc_F_get (f : ℕ → ℕ → ℤ) (dep : ℕ → ℕ) (n : ℕ)
    (hdep : ∀ M c, dep M < c → c * M ≤ n → f M c = 0) (N : ℕ) :
    ∀ e, e ≤ n → (tc_F f dep n N).getD e 0 = tc_P f N e := by
  induction N with
  | zero =>
    intro e he
    simp only [tc_F, tc_P]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  | succ N ih =>
    intro e he
    simp only [tc_F]
    rw [tc_H_get _ _ _ _ _ _ (by rw [tc_F_length]; omega), tc_P_succ]
    simp only [zero_add]
    have hU1 : Finset.range (dep (N + 1) + 1) ⊆ Finset.range (max (dep (N + 1)) (e / (N + 1)) + 1) := by
      intro c hc; rw [Finset.mem_range] at hc ⊢; omega
    have hU2 : Finset.range (e / (N + 1) + 1) ⊆ Finset.range (max (dep (N + 1)) (e / (N + 1)) + 1) := by
      intro c hc; rw [Finset.mem_range] at hc ⊢; omega
    rw [Finset.sum_subset hU1, ← Finset.sum_subset hU2]
    · refine Finset.sum_congr rfl (fun c hc => ?_)
      have hc' : c * (N + 1) ≤ e :=
        (Nat.le_div_iff_mul_le (by omega : 0 < N + 1)).1 (by have := Finset.mem_range.1 hc; omega)
      rw [if_pos hc', ih _ (by omega)]
    · intro c hc hnc
      have hcond : ¬ c * (N + 1) ≤ e := by
        intro h2
        apply hnc
        rw [Finset.mem_range]
        have : c ≤ e / (N + 1) := (Nat.le_div_iff_mul_le (by omega : 0 < N + 1)).2 h2
        omega
      rw [if_neg hcond, mul_zero]
    · intro c hc hnc
      rw [Finset.mem_range] at hnc
      by_cases h2 : c * (N + 1) ≤ e
      · have hc0 : ¬ c = 0 := by omega
        rw [if_neg hc0, hdep (N + 1) c (by omega) (by omega), zero_mul]
      · rw [if_neg h2, mul_zero]

def tc_dep (s n' i : ℕ) : ℕ := if i < s then 0 else if i % 2 = 0 then 1 else n' / i

theorem tc_dep_ok (A E : ℕ → Prop) [DecidablePred A] [DecidablePred E] (s n' : ℕ) (hA : ∀ i, i < s → ¬ A i) :
    ∀ M c, tc_dep s n' M < c → c * M ≤ n' → tc_char A E M c = 0 := by
  intro M c hd hc
  unfold tc_dep at hd
  unfold tc_char
  by_cases h1 : M < s
  · rw [if_pos (hA M h1)]
  · rw [if_neg h1] at hd
    by_cases hA' : A M
    · rw [if_neg (not_not.2 hA')]
      by_cases h2 : M % 2 = 0
      · rw [if_pos h2] at hd
        rw [if_pos (Nat.even_iff.2 h2), if_neg (fun h => by have := h.2; omega)]
      · rw [if_neg h2] at hd
        exfalso
        have hM : 0 < M := by omega
        have := (Nat.div_lt_iff_lt_mul hM).1 hd
        omega
    · rw [if_pos hA']

theorem tc_dot (a : List ℤ) : ∀ b : List ℤ, a.length = b.length →
    (List.zipWith (· * ·) a b).sum = ∑ j ∈ Finset.range a.length, a.getD j 0 * b.getD j 0 := by
  induction a with
  | nil => intro b _; simp
  | cons x xs ih =>
    intro b hb
    cases b with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
      rw [Finset.sum_range_succ', ih ys (by simpa using hb)]
      simp [add_comm]

def tc_T2 (k m n s : ℕ) : ℤ :=
  (List.zipWith (· * ·)
    (tc_F (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) (tc_dep s (n - s * m)) (n - s * m) (n - s * m))
    (tc_F (tc_char (fun i => s ≤ i) (fun _ => True)) (tc_dep s (n - s * m)) (n - s * m) (n - s * m)).reverse).sum

theorem tc_T2_eq (k m n s : ℕ) : tc_T2 k m n s = ∑ j ∈ Finset.range (n - s * m + 1),
    tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) (n - s * m) j *
      tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) (n - s * m) (n - s * m - j) := by
  unfold tc_T2
  rw [tc_dot _ _ (by rw [List.length_reverse, tc_F_length, tc_F_length]), tc_F_length]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ n - s * m := by have := Finset.mem_range.1 hj; omega
  rw [tc_F_get _ _ _ (tc_dep_ok _ _ s _ (fun i hi => Nat.not_le.2 hi)) _ _ hj']
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [tc_F_length]; omega),
    ← List.getD_eq_getElem?_getD, tc_F_length, Nat.add_sub_cancel,
    tc_F_get _ _ _ (tc_dep_ok _ _ s _ (fun i hi => Nat.not_le.2 hi)) _ _ (Nat.sub_le _ _)]

theorem two_color_c_prime_eq_smallest_part_table_sum (k m n : ℕ) (hm : 1 ≤ m) : two_color_c_prime k m n = ∑ s ∈ Finset.range (n + 1), if s % 2 = 1 ∧ s * m ≤ n then tc_T2 k m n s else 0 := by
  rw [tc_formula k m n hm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases ho : Odd s
  · have h1 : s % 2 = 1 := Nat.odd_iff.mp ho
    rw [if_pos ho]
    by_cases hle : s * m ≤ n
    · rw [if_pos ⟨h1, hle⟩, tc_T2_eq, Fin.sum_univ_eq_sum_range
        (fun nb => (tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) nb nb -
            tc_P (tc_fB0 k m s) nb nb) *
          tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) (n - nb) (n - nb)) (n + 1)]
      obtain ⟨n', rfl⟩ : ∃ n', n = s * m + n' := ⟨n - s * m, by omega⟩
      simp only [Nat.add_sub_cancel_left]
      rw [show s * m + n' + 1 = s * m + (n' + 1) by omega, Finset.sum_range_add]
      have hz : ∑ x ∈ Finset.range (s * m),
          (tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) x x - tc_P (tc_fB0 k m s) x x) *
            tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) (s * m + n' - x) (s * m + n' - x) = 0 :=
        Finset.sum_eq_zero (fun nb hnb => by
          rw [tc_blue_zero k m s nb ho.pos (Finset.mem_range.1 hnb), zero_mul])
      rw [hz, zero_add]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : j ≤ n' := by have := Finset.mem_range.1 hj; omega
      have hsm : s ≤ s * m + j := le_trans (Nat.le_mul_of_pos_right s hm) (Nat.le_add_right _ _)
      have eB : tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) (s * m + j) j =
          tc_P (tc_char (fun i => s ≤ i) (fun i => s + 2 * k - 1 ≤ i)) n' j :=
        (tc_P_stable _ j _ (Nat.le_add_left _ _)).trans (tc_P_stable _ j n' hj').symm
      have eG : tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) (s * m + n' - (s * m + j)) (s * m + n' - (s * m + j)) =
          tc_P (tc_char (fun i => s ≤ i) (fun _ => True)) n' (n' - j) := by
        rw [show s * m + n' - (s * m + j) = n' - j by omega]
        exact (tc_P_stable _ (n' - j) n' (Nat.sub_le _ _)).symm
      rw [tc_shift_lemma k m s ho hm (s * m + j) hsm, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, eB, eG]
    · rw [if_neg (fun h => hle h.2)]
      apply Finset.sum_eq_zero
      intro nb _
      rw [tc_blue_zero k m s nb.val ho.pos (by have := nb.isLt; omega), zero_mul]
  · rw [if_neg ho, if_neg (fun h => ho (Nat.odd_iff.mpr h.1))]
