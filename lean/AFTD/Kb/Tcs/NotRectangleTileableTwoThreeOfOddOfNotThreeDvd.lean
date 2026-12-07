import AFTD.Prelude
import AFTD.Kb.Tcs.RectangleTileable

/-!
# not_rectangle_tileable_two_three_of_odd_of_not_three_dvd

Topic: combinatorics   Node: f42c853ee758

Provenance: helper lemma. coloring obstruction for tiling by squares of side lengths 2 and 3, serving OP-2892

If n is odd and 3 does not divide m, then no rectangle of dimensions m by n can be tiled by squares of side lengths belonging to {2, 3}.
-/

open Finset in
def not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f (x : ℕ) : ℤ :=
  match x % 3 with
  | 0 => 1
  | 1 => 0
  | _ => -1

open Finset in
def not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g (y : ℕ) : ℤ :=
  if y % 2 = 0 then 1 else -1

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f_sum_three (r : ℕ) :
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f r +
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f (r + 1) +
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f (r + 2) = 0 := by
  have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases this with h0 | (h1 | h2)
  · have h_1 : (r + 1) % 3 = 1 := by omega
    have h_2 : (r + 2) % 3 = 2 := by omega
    simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f, h0, h_1, h_2]
  · have h_1 : (r + 1) % 3 = 2 := by omega
    have h_2 : (r + 2) % 3 = 0 := by omega
    simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f, h1, h_1, h_2]
  · have h_1 : (r + 1) % 3 = 0 := by omega
    have h_2 : (r + 2) % 3 = 1 := by omega
    simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f, h2, h_1, h_2]

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g_sum_two (c : ℕ) :
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g c +
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g (c + 1) = 0 := by
  have : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases this with h0 | h1
  · have h : (c + 1) % 2 = 1 := by omega
    simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g, h0, h]
  · have h : (c + 1) % 2 = 0 := by omega
    simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g, h1, h]

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_Ico_three_f (r : ℕ) :
    ∑ x ∈ Ico r (r + 3), not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f x = 0 := by
  have : Ico r (r + 3) = {r, r + 1, r + 2} := by
    ext a
    simp only [mem_Ico, mem_insert, mem_singleton]
    omega
  rw [this, sum_insert (by simp), sum_insert (by simp), sum_singleton]
  have := not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f_sum_three r
  omega

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_Ico_two_g (c : ℕ) :
    ∑ y ∈ Ico c (c + 2), not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g y = 0 := by
  have : Ico c (c + 2) = {c, c + 1} := by
    ext a
    simp only [mem_Ico, mem_insert, mem_singleton]
    omega
  rw [this, sum_insert (by simp), sum_singleton]
  exact not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g_sum_two c

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_filter_fin_eq_sum_Ico
    (m r s : ℕ) (hrs : r + s ≤ m) (f : ℕ → ℤ) :
    (∑ x ∈ Finset.filter (fun x : Fin m => r ≤ x.val ∧ x.val < r + s) Finset.univ, f x.val) =
    ∑ x ∈ Ico r (r + s), f x := by
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, mem_Ico] at ha ⊢
    exact ha
  · intro a1 ha1 a2 ha2 h
    exact Fin.ext h
  · intro b hb
    simp only [mem_Ico] at hb
    have hb_lt : b < m := by omega
    refine ⟨⟨b, hb_lt⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact hb
  · intro a ha
    rfl

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sq_sum_zero
    (m n : ℕ) (sq : Finset (Fin m × Fin n))
    (hs : ∃ s ∈ ({2, 3} : Set ℕ), 0 < s ∧ ∃ (r c : ℕ), r + s ≤ m ∧ c + s ≤ n ∧
      sq = Finset.filter (fun p : Fin m × Fin n =>
        r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s) Finset.univ) :
    ∑ p ∈ sq, not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f p.1.val *
              not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g p.2.val = 0 := by
  rcases hs with ⟨s, hs_mem, hs_pos, r, c, hr, hc, hsq⟩
  rw [hsq]
  have h_split : (Finset.filter (fun p : Fin m × Fin n =>
      r ≤ p.1.val ∧ p.1.val < r + s ∧ c ≤ p.2.val ∧ p.2.val < c + s) Finset.univ) =
      (Finset.filter (fun x : Fin m => r ≤ x.val ∧ x.val < r + s) Finset.univ) ×ˢ
      (Finset.filter (fun y : Fin n => c ≤ y.val ∧ y.val < c + s) Finset.univ) := by
    ext ⟨x, y⟩
    simp [and_assoc]
  rw [h_split, sum_product]
  change (∑ x ∈ Finset.filter (fun x : Fin m => r ≤ x.val ∧ x.val < r + s) Finset.univ,
          ∑ y ∈ Finset.filter (fun y : Fin n => c ≤ y.val ∧ y.val < c + s) Finset.univ,
          not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f x.val *
          not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g y.val) = 0
  rw [← sum_mul_sum]
  rw [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_filter_fin_eq_sum_Ico m r s hr,
      not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_filter_fin_eq_sum_Ico n c s hc]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs_mem
  rcases hs_mem with rfl | rfl
  · rw [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_Ico_two_g c, mul_zero]
  · rw [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_Ico_three_f r, zero_mul]

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_range_g (n : ℕ) :
    ∑ y ∈ range n, not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g y =
    if n % 2 = 1 then 1 else 0 := by
  induction' n with n ih
  · simp
  · rw [sum_range_succ, ih]
    have : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases this with h0 | h1
    · have h : (n + 1) % 2 = 1 := by omega
      simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g, h0, h]
    · have h : (n + 1) % 2 = 0 := by omega
      simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g, h1, h]

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_range_f (m : ℕ) :
    ∑ x ∈ range m, not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f x =
    if m % 3 = 0 then 0 else 1 := by
  induction' m with m ih
  · simp
  · rw [sum_range_succ, ih]
    have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h0 | (h1 | h2)
    · have h : (m + 1) % 3 = 1 := by omega
      simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f, h0, h]
    · have h : (m + 1) % 3 = 2 := by omega
      simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f, h1, h]
    · have h : (m + 1) % 3 = 0 := by omega
      simp [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f, h2, h]

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_total_sum_eq_one
    (m n : ℕ) (hn : Odd n) (hm : ¬ 3 ∣ m) :
    (∑ p : Fin m × Fin n, not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f p.1.val *
                          not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g p.2.val) = 1 := by
  rw [univ_product_univ.symm, sum_product]
  change (∑ x : Fin m, ∑ y : Fin n,
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f x.val *
    not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g y.val) = 1
  rw [← sum_mul_sum]
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  rw [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_range_f m,
      not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_range_g n]
  have hm3 : m % 3 ≠ 0 := by
    intro h
    apply hm
    exact Nat.dvd_of_mod_eq_zero h
  have hn2 : n % 2 = 1 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  simp [hm3, hn2]

open Finset in
lemma not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_partition_eq
    {α : Type*} [DecidableEq α] [Fintype α] {M : Type*} [AddCommMonoid M]
    (P : Finset (Finset α))
    (h_part : ∀ p : α, ∃! sq ∈ P, p ∈ sq)
    (f : α → M) :
    ∑ p : α, f p = ∑ sq ∈ P, ∑ p ∈ sq, f p := by
  have h_disj : (P : Set (Finset α)).PairwiseDisjoint id := by
    intro s1 hs1 s2 hs2 hne
    rw [Function.onFun, id, id, disjoint_iff_ne]
    intro x hx y hy hxy
    subst hxy
    obtain ⟨sq, hsq, huniq⟩ := h_part x
    have e1 : s1 = sq := huniq s1 ⟨hs1, hx⟩
    have e2 : s2 = sq := huniq s2 ⟨hs2, hy⟩
    exact hne (e1.trans e2.symm)
  have h_union : P.biUnion id = Finset.univ := by
    ext p
    simp only [mem_biUnion, id, mem_univ, iff_true]
    obtain ⟨sq, hsq, _⟩ := h_part p
    exact ⟨sq, hsq.1, hsq.2⟩
  rw [← h_union, sum_biUnion h_disj]
  rfl

/-- No rectangle with odd width and height not divisible by 3 can be tiled by squares of side lengths 2 and 3. -/
theorem not_rectangle_tileable_two_three_of_odd_of_not_three_dvd
    (m n : ℕ) (hn : Odd n) (hm : ¬ 3 ∣ m) : ¬ rectangle_tileable {2, 3} m n := by
  open Finset in
  intro ⟨P, hP_sq, hP_part⟩
  have h_sum_zero : (∑ p : Fin m × Fin n,
      not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f p.1.val *
      not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g p.2.val) = 0 := by
    rw [not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sum_partition_eq P hP_part]
    have : (∑ sq ∈ P, ∑ p ∈ sq,
        not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_f p.1.val *
        not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_g p.2.val) =
        ∑ sq ∈ P, (0 : ℤ) := by
      refine sum_congr rfl ?_
      intro sq hsq
      exact not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_sq_sum_zero m n sq (hP_sq sq hsq)
    rw [this, sum_const_zero]
  have h_sum_one := not_rectangle_tileable_two_three_of_odd_of_not_three_dvd_total_sum_eq_one m n hn hm
  rw [h_sum_zero] at h_sum_one
  revert h_sum_one
  decide
