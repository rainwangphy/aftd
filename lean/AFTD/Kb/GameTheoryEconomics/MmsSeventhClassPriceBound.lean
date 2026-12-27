import AFTD.Prelude

/-!
# mms_seventh_class_price_bound

Topic: fair_division   Node: e807060c7dc6

Provenance: helper lemma. OP-4106, IN-2882. Numerical inequality for the two types of class. See state/campaigns/subadditive_one_seventh_mms/layers.md.

Split a finite index set into strong and weak indices, counting the strong twice and the weak once to total 2n. Give each 0 < Q ≤ P ≤ 1 and r ≥ 0, with sums of min(Q,2q) and P equal to nq and np, where q > 0. For q ≤ 1/3 suppose rQ ≥ q at each strong index and the sum of rQ at any distinct weak pair is at least q/2. Otherwise require rP ≥ 3q/2 and rQ ≥ min(3q/2,max(1/3,2p/3)) on the strong indices, and sum of rQ at least 3q/5 on any distinct weak pair. Then the sum of the r is at least n−3/4.
-/

open Finset
set_option maxHeartbeats 700000

private theorem seventh_weak_price {ι : Type} [DecidableEq ι] (T : Finset ι)
    (r u : ι → ℝ) (hr : ∀ j, 0 ≤ r j) (hu : ∀ j, 0 ≤ u j) (size : T.card ≠ 1)
    (pair : ∀ j ∈ T, ∀ k ∈ T, j ≠ k →
      5/3 ≤ u j ∨ 5/3 ≤ u k ∨ 1/2 ≤ r j * u j + r k * u k) :
    (T.card : ℝ) - 3/4 ≤ ∑ j ∈ T, (r j + u j) := by
  have minor (S : Finset ι) (h : ∀ j ∈ S, 1 ≤ r j + u j) :
      (S.card : ℝ) ≤ ∑ j ∈ S, (r j + u j) := by
    have b : (∑ _j ∈ S, (1:ℝ)) ≤ ∑ j ∈ S, (r j + u j) := sum_le_sum h
    simpa only [sum_const, nsmul_eq_mul, mul_one] using b
  by_cases h : ∀ j ∈ T, 1 ≤ r j + u j
  · linarith only [minor T h]
  push Not at h
  obtain ⟨a,ha,hdef⟩ := h
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ T, b ≠ a := by
    by_contra! none
    have eq : T = {a} := Subset.antisymm
      (fun j hj => mem_singleton.mpr (none j hj)) (singleton_subset_iff.mpr ha)
    exact size (by simp [eq])
  have low (j : ι) (hj : r j + u j < 1) : r j * u j < 1/4 := by
    have hh := mul_pos (sub_pos.mpr hj)
      (add_pos_of_pos_of_nonneg (show (0:ℝ) < 1 by norm_num) (add_nonneg (hr j) (hu j)))
    linarith only [hh, sq_nonneg (r j - u j)]
  have ok (j) (hj : j ∈ T.erase a) : 1 ≤ r j + u j := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    by_contra! bad
    rcases pair a ha j mem ne.symm with x | x | x
    · linarith only [hr a, hdef, x]
    · linarith only [hr j, bad, x]
    · linarith only [low a hdef, low j bad, x]
  have two : 5/4 ≤ (r b + u b) + (r a + u a) := by
    rcases pair b hb a ha hne with x | x | x
    · linarith only [hr a, hu a, hr b, x]
    · linarith only [hr a, hr b, hu b, x]
    have cross := mul_nonneg (add_nonneg (hr b) (hu b)) (add_nonneg (hr a) (hu a))
    have sq : 2 ≤ (r b + u b + (r a + u a))^2 := by
      linarith only [sq_nonneg (r b - u b), sq_nonneg (r a - u a), cross, x]
    by_contra! bad
    have z := mul_nonneg (sub_nonneg.mpr bad.le)
      (add_nonneg (show (0:ℝ) ≤ 5/4 by norm_num)
        (add_nonneg (add_nonneg (hr b) (hu b)) (add_nonneg (hr a) (hu a))))
    linarith only [sq,z]
  have hb' := mem_erase.mpr ⟨hne,hb⟩
  have rest := minor ((T.erase a).erase b) fun j hj => ok j (mem_erase.mp hj).2
  have card : ((T.erase a).erase b).card + 2 = T.card := by
    have s := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem hb', card_erase_of_mem ha]
    omega
  have cast : (((T.erase a).erase b).card : ℝ) + 2 = T.card := by exact_mod_cast card
  rw [← sum_erase_add _ _ ha, ← sum_erase_add _ _ hb']
  linarith only [two, rest, cast]

private theorem seventh_price_combine {ι : Type} [Fintype ι]
    (n : ℕ) (strong : ι → Prop) [DecidablePred strong]
    (count : 2 * (univ.filter strong).card +
      (univ.filter (fun j => ¬ strong j)).card = 2 * n)
    (r u : ι → ℝ) (hr : ∀ j, 0 ≤ r j) (hu : ∀ j, 0 ≤ u j)
    (total : ∑ j, u j = n)
    (good : ∀ j, strong j → 1 ≤ r j * u j ∨ 2 ≤ r j + u j)
    (pair : ∀ j k, ¬ strong j → ¬ strong k → j ≠ k →
      5/3 ≤ u j ∨ 5/3 ≤ u k ∨ 1/2 ≤ r j * u j + r k * u k) :
    (n : ℝ) - 3/4 ≤ ∑ j, r j := by
  classical
  let S := univ.filter strong
  let T := univ.filter (fun j => ¬ strong j)
  change 2*S.card + T.card = 2*n at count
  have nw := seventh_weak_price T r u hr hu (by omega)
    (fun j hj k hk => pair j k (mem_filter.mp hj).2 (mem_filter.mp hk).2)
  have hs : (∑ _j ∈ S, (2:ℝ)) ≤ ∑ j ∈ S, (r j + u j) := by
    refine sum_le_sum ?_
    intro j hj
    rcases good j (mem_filter.mp hj).2 with h|h
    · by_contra! bad
      have hh := mul_pos (sub_pos.mpr bad)
        (add_pos_of_pos_of_nonneg (show (0:ℝ) < 2 by norm_num) (add_nonneg (hr j) (hu j)))
      linarith only [h, hh, sq_nonneg (r j - u j)]
    exact h
  rw [sum_const, nsmul_eq_mul] at hs
  have ct : 2*(S.card : ℝ) + T.card = 2*n := by exact_mod_cast count
  have comb : (∑ j ∈ S, (r j + u j)) + (∑ j ∈ T, (r j + u j)) =
      ∑ j, (r j + u j) := sum_filter_add_sum_filter_not _ strong _
  conv_rhs at comb => rw [sum_add_distrib, total]
  linarith only [ct,comb,hs,nw]

theorem mms_seventh_class_price_bound {ι : Type} [Fintype ι]
    (n : ℕ) (strong : ι → Prop) [DecidablePred strong]
    (count : 2 * (Finset.univ.filter strong).card +
      (Finset.univ.filter (fun j => ¬ strong j)).card = 2 * n)
    (q p : ℝ) (Q P r : ι → ℝ) (hq : 0 < q)
    (pos : ∀ j, 0 < Q j) (order : ∀ j, Q j ≤ P j) (unit : ∀ j, P j ≤ 1)
    (qsum : (∑ j, min (Q j) (2*q)) = n*q)
    (psum : (∑ j, P j) = n*p)
    (nonneg : ∀ j, 0 ≤ r j)
    (good : ∀ j, strong j → if q ≤ 1/3 then q ≤ r j * Q j
      else 3*q/2 ≤ r j * P j ∧ min (3*q/2) (max (1/3) (2*p/3)) ≤ r j * Q j)
    (pair : ∀ j k, ¬ strong j → ¬ strong k → j ≠ k →
      (if q ≤ 1/3 then q/2 else 3*q/5) ≤ r j * Q j + r k * Q k) :
    (n : ℝ) - 3/4 ≤ ∑ j, r j := by
  have separated (good' : ∀ j, strong j → q ≤ r j * Q j) :
      (n : ℝ) - 3/4 ≤ ∑ j, r j := by
    let u (j) := min (Q j) (2*q) / q
    have hu (j) : 0 ≤ u j := div_nonneg (le_min (pos j).le (by positivity)) hq.le
    have total : ∑ j, u j = n := by
      dsimp only [u]
      rw [← sum_div, qsum, mul_div_cancel_right₀ _ hq.ne']
    have cap (j) (h : 2*q ≤ Q j) : u j = 2 := by
      dsimp only [u]
      rw [min_eq_right h, mul_div_cancel_right₀ _ hq.ne']
    refine seventh_price_combine n strong count r u nonneg hu total ?_ ?_
    · intro j hj
      rcases le_total (Q j) (2*q) with h|h
      · left
        dsimp only [u]
        rw [min_eq_left h, ← mul_div_assoc, le_div_iff₀ hq, one_mul]
        exact good' j hj
      right
      rw [cap j h]
      linarith only [nonneg j]
    intro j k hj hk hne
    rcases le_total (2*q) (Q j) with a|a
    · left
      rw [cap j a]
      norm_num
    rcases le_total (2*q) (Q k) with b|b
    · right; left
      rw [cap k b]
      norm_num
    right; right
    have t := pair j k hj hk hne
    dsimp only [u]
    rw [min_eq_left a,min_eq_left b,← mul_div_assoc,← mul_div_assoc,
      ← add_div,le_div_iff₀ hq]
    split at t <;> linarith only [t,hq]
  by_cases low : q ≤ 1/3
  · apply separated
    intro j hj
    simpa only [if_pos low] using good j hj
  by_cases high : 3*q ≤ 2*p
  · apply separated
    intro j hj
    have b := good j hj
    rw [if_neg low] at b
    exact le_trans (le_min (by linarith only [hq]) (le_max_of_le_right (by linarith only [high]))) b.2
  -- Mix the two price tests only when neither single comparison suffices.
  by_cases nz : n = 0
  · have h : 0 ≤ ∑ j, r j := sum_nonneg fun j _ => nonneg j
    rw [nz, Nat.cast_zero]
    linarith only [h]
  have den : 0 < 3*q + 2*p := by
    have ppos : 0 ≤ (n:ℝ)*p := by
      rw [← psum]
      exact sum_nonneg fun j _ => (pos j).le.trans (order j)
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero nz
    have pp : 0 ≤ p := nonneg_of_mul_nonneg_right ppos hn
    linarith only [pp,hq]
  let u (j) := (3 * min (Q j) (2*q) + 2 * P j) / (3*q + 2*p)
  have hu (j) : 0 ≤ u j :=
    div_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (le_min (pos j).le (by positivity)))
      (mul_nonneg (by norm_num) ((pos j).le.trans (order j)))) den.le
  have total : ∑ j, u j = n := by
    dsimp only [u]
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, qsum, psum, div_eq_iff den.ne']
    ring
  have mul (j) : u j * (3*q+2*p) = 3 * min (Q j) (2*q) + 2 * P j :=
    div_mul_cancel₀ _ den.ne'
  have cap (j) (h : 2*q ≤ Q j) : 5/3 ≤ u j := by
    have b := mul j
    rw [min_eq_right h] at b
    apply le_of_mul_le_mul_right _ den
    linarith only [b, order j, h, high]
  have lowU (j) (h : Q j ≤ 2*q) : 5 * (r j * Q j) ≤ 6*q*(r j * u j) := by
    have b := mul j
    rw [min_eq_left h] at b
    have est : 5* Q j ≤ 6*q*u j := by
      linarith only [b, order j, mul_le_mul_of_nonneg_right (not_le.mp high).le (hu j)]
    linarith only [mul_le_mul_of_nonneg_left est (nonneg j)]
  refine seventh_price_combine n strong count r u nonneg hu total ?_ ?_
  · intro j hj
    have b := good j hj
    rw [if_neg low] at b
    obtain ⟨hpj,hqj⟩ := b
    have uthird : 1/3 ≤ r j * Q j :=
      le_trans (le_min (by linarith only [low]) (le_max_left _ _)) hqj
    rcases le_total (2*q) (Q j) with h|h
    · right
      linarith only [cap j h,uthird,
        mul_le_mul_of_nonneg_left ((order j).trans (unit j)) (nonneg j)]
    left
    have qq : 2*p/3 ≤ r j * Q j :=
      le_trans (le_min (by linarith only [hq,high]) (le_max_right _ _)) hqj
    have m := mul j
    rw [min_eq_left h] at m
    apply le_of_mul_le_mul_right _ den
    linarith only [congrArg (fun t => r j * t) m, hpj, qq]
  intro j k hj hk hne
  rcases le_total (2*q) (Q j) with a|a
  · exact Or.inl (cap j a)
  rcases le_total (2*q) (Q k) with b|b
  · exact Or.inr (Or.inl (cap k b))
  right; right
  have t := pair j k hj hk hne
  rw [if_neg low] at t
  apply le_of_mul_le_mul_left _ hq
  linarith only [lowU j a,lowU k b,t]
