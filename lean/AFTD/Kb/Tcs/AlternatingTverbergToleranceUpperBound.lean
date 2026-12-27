import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_tolerance_upper_bound

Topic: combinatorics   Node: 1d6ff305f426

Provenance: formalization of a published result. Source: scout/2612-40327-alternating-tverberg-partitions-with-tolerance.md:128

For all integers d ≥ 1, r ≥ 2, and t ≥ 0, the alternating Tverberg number c_t(d,r) satisfies c_t(d,r) ≤ c_0(d,r) + r * t.
-/

lemma alternating_tverberg_tolerance_upper_bound_next_exists
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (k a : ℕ) :
    ∃ a', a ≤ a' ∧ k + r * a' ∉ bad := by
  refine ⟨a + N, by omega, ?_⟩
  intro hmem
  have hj := hbad _ hmem
  have h1 : a + N ≤ r * (a + N) := le_mul_of_one_le_left' hr
  have h2 : r * (a + N) ≤ k + r * (a + N) := Nat.le_add_left _ _
  omega

noncomputable def alternating_tverberg_tolerance_upper_bound_next
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (k a : ℕ) : ℕ :=
  Nat.find (alternating_tverberg_tolerance_upper_bound_next_exists r N hr bad hbad k a)

noncomputable def alternating_tverberg_tolerance_upper_bound_A
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) : ℕ → ℕ
  | 0 => alternating_tverberg_tolerance_upper_bound_next r N hr bad hbad 0 0
  | k + 1 =>
      alternating_tverberg_tolerance_upper_bound_next r N hr bad hbad (k + 1)
        (alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k)

lemma alternating_tverberg_tolerance_upper_bound_A_step_ge
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (k : ℕ) :
    alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k ≤
      alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad (k + 1) := by
  exact (Nat.find_spec (alternating_tverberg_tolerance_upper_bound_next_exists r N hr bad hbad (k + 1)
    (alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k))).1

lemma alternating_tverberg_tolerance_upper_bound_A_mono
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) :
    Monotone (alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (alternating_tverberg_tolerance_upper_bound_A_step_ge r N hr bad hbad j)

lemma alternating_tverberg_tolerance_upper_bound_A_notmem_zero
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) :
    0 + r * alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad 0 ∉ bad := by
  exact (Nat.find_spec (alternating_tverberg_tolerance_upper_bound_next_exists r N hr bad hbad 0 0)).2

lemma alternating_tverberg_tolerance_upper_bound_A_notmem_succ
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (k : ℕ) :
    (k + 1) + r * alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad (k + 1) ∉ bad := by
  exact (Nat.find_spec (alternating_tverberg_tolerance_upper_bound_next_exists r N hr bad hbad (k + 1)
    (alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k))).2

lemma alternating_tverberg_tolerance_upper_bound_A_hits_zero
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) {a : ℕ}
    (ha : a < alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad 0) :
    0 + r * a ∈ bad := by
  by_contra h
  have hp : 0 ≤ a ∧ 0 + r * a ∉ bad := ⟨Nat.zero_le a, h⟩
  exact (Nat.find_min (alternating_tverberg_tolerance_upper_bound_next_exists r N hr bad hbad 0 0) ha) hp

lemma alternating_tverberg_tolerance_upper_bound_A_hits_succ
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (k : ℕ) {a : ℕ}
    (hlo : alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k ≤ a)
    (ha : a < alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad (k + 1)) :
    (k + 1) + r * a ∈ bad := by
  by_contra h
  have hp : alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k ≤ a ∧
      (k + 1) + r * a ∉ bad := ⟨hlo, h⟩
  exact (Nat.find_min (alternating_tverberg_tolerance_upper_bound_next_exists r N hr bad hbad (k + 1)
    (alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad k)) ha) hp

def alternating_tverberg_tolerance_upper_bound_lo (A : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else A (k - 1)

def alternating_tverberg_tolerance_upper_bound_D (r : ℕ) (A : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range (A k - alternating_tverberg_tolerance_upper_bound_lo A k)).image
    (fun d => k + r * (alternating_tverberg_tolerance_upper_bound_lo A k + d))

lemma alternating_tverberg_tolerance_upper_bound_lo_le (A : ℕ → ℕ) (hmono : Monotone A) (k : ℕ) :
    alternating_tverberg_tolerance_upper_bound_lo A k ≤ A k := by
  cases k with
  | zero => simp [alternating_tverberg_tolerance_upper_bound_lo]
  | succ k =>
      simp [alternating_tverberg_tolerance_upper_bound_lo]
      exact hmono (Nat.le_succ k)

lemma alternating_tverberg_tolerance_upper_bound_D_subset_bad
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (A : ℕ → ℕ) (hmono : Monotone A)
    (h0 : ∀ a < A 0, 0 + r * a ∈ bad)
    (hs : ∀ k a, A k ≤ a → a < A (k + 1) → (k + 1) + r * a ∈ bad)
    (k : ℕ) :
    alternating_tverberg_tolerance_upper_bound_D r A k ⊆ bad := by
  intro x hx
  rw [alternating_tverberg_tolerance_upper_bound_D, Finset.mem_image] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  rw [Finset.mem_range] at hd
  have hlo := alternating_tverberg_tolerance_upper_bound_lo_le A hmono k
  have hlt : alternating_tverberg_tolerance_upper_bound_lo A k + d < A k := by omega
  have hge : alternating_tverberg_tolerance_upper_bound_lo A k ≤
      alternating_tverberg_tolerance_upper_bound_lo A k + d := Nat.le_add_right _ _
  cases k with
  | zero =>
      have hbad' := h0 d (by simpa [alternating_tverberg_tolerance_upper_bound_lo] using hlt)
      simpa [alternating_tverberg_tolerance_upper_bound_lo] using hbad'
  | succ k =>
      have hlo_eq : alternating_tverberg_tolerance_upper_bound_lo A (k + 1) = A k := by
        simp [alternating_tverberg_tolerance_upper_bound_lo]
      have hge' : A k ≤ alternating_tverberg_tolerance_upper_bound_lo A (k + 1) + d := by
        rw [hlo_eq]; exact hge
      have hlt' : alternating_tverberg_tolerance_upper_bound_lo A (k + 1) + d < A (k + 1) := by
        rw [hlo_eq]; exact hlt
      exact hs k _ hge' hlt'

lemma alternating_tverberg_tolerance_upper_bound_D_card
    (r : ℕ) (A : ℕ → ℕ) (k : ℕ) (hr : 0 < r) :
    (alternating_tverberg_tolerance_upper_bound_D r A k).card =
      A k - alternating_tverberg_tolerance_upper_bound_lo A k := by
  rw [alternating_tverberg_tolerance_upper_bound_D]
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro d1 d2 h
    have h1 : r * (alternating_tverberg_tolerance_upper_bound_lo A k + d1) =
        r * (alternating_tverberg_tolerance_upper_bound_lo A k + d2) := Nat.add_left_cancel h
    have h2 : alternating_tverberg_tolerance_upper_bound_lo A k + d1 =
        alternating_tverberg_tolerance_upper_bound_lo A k + d2 := Nat.mul_left_cancel hr h1
    exact Nat.add_left_cancel h2

lemma alternating_tverberg_tolerance_upper_bound_D_disjoint
    (r : ℕ) (A : ℕ → ℕ) (k1 k2 : ℕ) (hr : 0 < r) (hmono : Monotone A) (hk : k1 < k2) :
    Disjoint (alternating_tverberg_tolerance_upper_bound_D r A k1)
      (alternating_tverberg_tolerance_upper_bound_D r A k2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [alternating_tverberg_tolerance_upper_bound_D, Finset.mem_image] at hx1 hx2
  obtain ⟨d1, hd1, hx1⟩ := hx1
  obtain ⟨d2, hd2, hx2⟩ := hx2
  rw [Finset.mem_range] at hd1 hd2
  let a1 := alternating_tverberg_tolerance_upper_bound_lo A k1 + d1
  let a2 := alternating_tverberg_tolerance_upper_bound_lo A k2 + d2
  have ha1lt : a1 < A k1 := by
    have hlo := alternating_tverberg_tolerance_upper_bound_lo_le A hmono k1
    dsimp [a1]; omega
  have ha2ge : alternating_tverberg_tolerance_upper_bound_lo A k2 ≤ a2 := by
    dsimp [a2]; omega
  have heq : k1 + r * a1 = k2 + r * a2 := by
    dsimp [a1, a2]
    exact hx1.trans hx2.symm
  have hmod : k1 % r = k2 % r := by
    have e1 : (k1 + r * a1) % r = k1 % r := Nat.add_mul_mod_self_left k1 r a1
    have e2 : (k2 + r * a2) % r = k2 % r := Nat.add_mul_mod_self_left k2 r a2
    rw [heq] at e1
    exact e1.symm.trans e2
  have hmodEq : Nat.ModEq r k1 k2 := hmod
  have hdvd : r ∣ k2 - k1 := (Nat.modEq_iff_dvd' (le_of_lt hk)).mp hmodEq
  obtain ⟨q, hq⟩ := hdvd
  have hk2eq : k2 = k1 + r * q := by omega
  have hqpos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := Nat.eq_zero_of_not_pos hq0
    subst hqeq
    simp at hq
    omega
  have ha1eq : a1 = q + a2 := by
    have h' : k1 + r * a1 = k1 + r * (q + a2) := by
      calc k1 + r * a1 = k2 + r * a2 := heq
        _ = (k1 + r * q) + r * a2 := by rw [hk2eq]
        _ = k1 + r * (q + a2) := by ring
    exact Nat.mul_left_cancel hr (Nat.add_left_cancel h')
  have hA1_le : A k1 ≤ a2 := by
    have hle : k1 ≤ k2 - 1 := by omega
    have hk2ne : k2 ≠ 0 := by omega
    have hlo2 : alternating_tverberg_tolerance_upper_bound_lo A k2 = A (k2 - 1) := by
      simp [alternating_tverberg_tolerance_upper_bound_lo, hk2ne]
    calc A k1 ≤ A (k2 - 1) := hmono hle
      _ = alternating_tverberg_tolerance_upper_bound_lo A k2 := hlo2.symm
      _ ≤ a2 := ha2ge
  omega

lemma alternating_tverberg_tolerance_upper_bound_sum_delta
    (A : ℕ → ℕ) (hmono : Monotone A) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1),
      (A k - alternating_tverberg_tolerance_upper_bound_lo A k) = A K := by
  induction K with
  | zero => simp [alternating_tverberg_tolerance_upper_bound_lo]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      have hlo : alternating_tverberg_tolerance_upper_bound_lo A (K + 1) = A K := by
        simp [alternating_tverberg_tolerance_upper_bound_lo]
      rw [hlo]
      exact Nat.add_sub_cancel' (hmono (Nat.le_succ K))

lemma alternating_tverberg_tolerance_upper_bound_A_le_card
    (r N : ℕ) (hr : 1 ≤ r) (bad : Finset ℕ)
    (hbad : ∀ j ∈ bad, j < N) (K : ℕ) :
    alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad K ≤ bad.card := by
  let A := alternating_tverberg_tolerance_upper_bound_A r N hr bad hbad
  have hmono : Monotone A := alternating_tverberg_tolerance_upper_bound_A_mono r N hr bad hbad
  have h0 : ∀ a < A 0, 0 + r * a ∈ bad := by
    intro a ha
    exact alternating_tverberg_tolerance_upper_bound_A_hits_zero r N hr bad hbad ha
  have hs : ∀ k a, A k ≤ a → a < A (k + 1) → (k + 1) + r * a ∈ bad := by
    intro k a h1 h2
    exact alternating_tverberg_tolerance_upper_bound_A_hits_succ r N hr bad hbad k h1 h2
  let S := (Finset.range (K + 1)).biUnion (alternating_tverberg_tolerance_upper_bound_D r A)
  have hsub : S ⊆ bad := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    exact alternating_tverberg_tolerance_upper_bound_D_subset_bad r N hr bad hbad A hmono h0 hs k hxk
  have hcardS : S.card ≤ bad.card := Finset.card_le_card hsub
  have hpair : (↑(Finset.range (K + 1)) : Set ℕ).PairwiseDisjoint
      (alternating_tverberg_tolerance_upper_bound_D r A) := by
    intro k1 hk1 k2 hk2 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact alternating_tverberg_tolerance_upper_bound_D_disjoint r A k1 k2 (by omega) hmono hlt
    · exact (alternating_tverberg_tolerance_upper_bound_D_disjoint r A k2 k1 (by omega) hmono hgt).symm
  have hcardSum : S.card = ∑ k ∈ Finset.range (K + 1),
      (alternating_tverberg_tolerance_upper_bound_D r A k).card :=
    Finset.card_biUnion hpair
  have hcardEach : ∀ k ∈ Finset.range (K + 1),
      (alternating_tverberg_tolerance_upper_bound_D r A k).card =
        A k - alternating_tverberg_tolerance_upper_bound_lo A k := by
    intro k hk
    exact alternating_tverberg_tolerance_upper_bound_D_card r A k (by omega)
  rw [hcardSum, Finset.sum_congr rfl hcardEach] at hcardS
  have hsum := alternating_tverberg_tolerance_upper_bound_sum_delta A hmono K
  rw [hsum] at hcardS
  exact hcardS

lemma alternating_tverberg_tolerance_upper_bound_subsequence
    (r t M : ℕ) (hr : 2 ≤ r) (Y : Finset (Fin (M + r * t))) (hY : Y.card ≤ t) :
    ∃ s : Fin M ↪o Fin (M + r * t),
      (∀ k : Fin M, (s k).val % r = k.val % r) ∧
      (∀ k : Fin M, s k ∉ Y) := by
  let N := M + r * t
  let bad : Finset ℕ := Y.image (fun x : Fin N => x.val)
  have hbad_mem : ∀ j ∈ bad, j < N := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    exact x.isLt
  have hbad_card : bad.card ≤ t := by
    have himg : bad.card = Y.card := by
      exact Finset.card_image_of_injective Y (fun a b h => Fin.ext h)
    omega
  let A := alternating_tverberg_tolerance_upper_bound_A r N (by omega) bad hbad_mem
  have hAmono : Monotone A :=
    alternating_tverberg_tolerance_upper_bound_A_mono r N (by omega) bad hbad_mem
  have hAle : ∀ k, A k ≤ t := fun k =>
    le_trans (alternating_tverberg_tolerance_upper_bound_A_le_card r N (by omega) bad hbad_mem k) hbad_card
  have hval_lt : ∀ k : Fin M, k.val + r * A k.val < N := by
    intro k
    have hk := k.isLt
    have hAt := hAle k.val
    have hmul : r * A k.val ≤ r * t := Nat.mul_le_mul_left r hAt
    dsimp [N]
    omega
  let sfun : Fin M → Fin N := fun k => ⟨k.val + r * A k.val, hval_lt k⟩
  have hstrict : StrictMono sfun := by
    intro k1 k2 hk12
    have hval12 : k1.val < k2.val := Fin.lt_def.mp hk12
    have hAle12 : A k1.val ≤ A k2.val := hAmono (Nat.le_of_lt hval12)
    have hlt : k1.val + r * A k1.val < k2.val + r * A k2.val := by
      have hmul : r * A k1.val ≤ r * A k2.val := Nat.mul_le_mul_left r hAle12
      omega
    exact Fin.lt_def.mpr hlt
  have hAnot : ∀ k : ℕ, k + r * A k ∉ bad := by
    intro k
    cases k with
    | zero => exact alternating_tverberg_tolerance_upper_bound_A_notmem_zero r N (by omega) bad hbad_mem
    | succ k => exact alternating_tverberg_tolerance_upper_bound_A_notmem_succ r N (by omega) bad hbad_mem k
  refine ⟨OrderEmbedding.ofStrictMono sfun hstrict, ?_, ?_⟩
  · intro k
    change (sfun k).val % r = k.val % r
    dsimp [sfun]
    rw [Nat.add_mul_mod_self_left]
  · intro k hkY
    have hmem : (sfun k).val ∈ bad := by
      rw [Finset.mem_image]
      exact ⟨sfun k, hkY, rfl⟩
    have hnot : k.val + r * A k.val ∉ bad := hAnot k.val
    exact hnot hmem

/-- Upper bound on the alternating Tverberg number: c_t(d,r) ≤ c_0(d,r) + r * t. -/
theorem alternating_tverberg_tolerance_upper_bound (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (t : ℕ) :
    alternating_tverberg_number d r t ≤ alternating_tverberg_number d r 0 + r * t := by
  let S0 : Set ℕ := {n | alternating_tverberg_tolerant d r 0 n}
  let St : Set ℕ := {n | alternating_tverberg_tolerant d r t n}
  by_cases hne : S0.Nonempty
  · let M := alternating_tverberg_number d r 0
    have hM : alternating_tverberg_tolerant d r 0 M := by
      have h := Nat.sInf_mem hne
      dsimp [M, alternating_tverberg_number, S0] at h ⊢
      exact h
    have hN : alternating_tverberg_tolerant d r t (M + r * t) := by
      intro p hp Y hY
      obtain ⟨s, hsres, hsnot⟩ :=
        alternating_tverberg_tolerance_upper_bound_subsequence r t M hr Y hY
      let q : Fin M → Fin d → ℝ := fun k => p (s k)
      have hq : is_order_type_homogeneous d M q := by
        rcases hp with hp | hp
        · left
          intro g
          have hg := hp (g.comp s)
          simpa [q] using hg
        · right
          intro g
          have hg := hp (g.comp s)
          simpa [q] using hg
      have hq0 := hM q hq ∅ (by simp)
      obtain ⟨x, hx⟩ := hq0
      refine ⟨x, ?_⟩
      rw [Set.mem_iInter] at hx ⊢
      intro i
      have hxi : x ∈ convexHull ℝ (q '' {k : Fin M | k.val % r = i.val ∧ k ∉ (∅ : Finset (Fin M))}) :=
        hx i
      refine convexHull_mono ?_ hxi
      intro y hy
      rw [Set.mem_image] at hy ⊢
      obtain ⟨k, hk, rfl⟩ := hy
      refine ⟨s k, ?_, ?_⟩
      · constructor
        · have hres := hsres k
          rw [hres]
          exact hk.1
        · exact hsnot k
      · rfl
    have hle : alternating_tverberg_number d r t ≤ M + r * t := by
      unfold alternating_tverberg_number
      exact Nat.sInf_le hN
    exact hle
  · have hS0empty : S0 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro n hn
      exact hne ⟨n, hn⟩
    have hStempty : St = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro n hn
      apply hne
      refine ⟨n, ?_⟩
      intro p hp Y hY
      exact hn p hp Y (le_trans hY (Nat.zero_le t))
    have hEt : alternating_tverberg_number d r t = 0 := by
      unfold alternating_tverberg_number
      exact Nat.sInf_eq_zero.mpr (Or.inr hStempty)
    have hE0 : alternating_tverberg_number d r 0 = 0 := by
      unfold alternating_tverberg_number
      exact Nat.sInf_eq_zero.mpr (Or.inr hS0empty)
    rw [hEt, hE0]
    exact Nat.zero_le _
