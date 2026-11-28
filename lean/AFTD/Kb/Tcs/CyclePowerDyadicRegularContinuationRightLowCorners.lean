import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicRegularContinuationRightRankPartner

/-!
# cycle_power_dyadic_regular_continuation_right_low_corners

Topic: combinatorics   Node: 5f6af47340c7

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. The remaining offsets of the first conclusion of cycle_power_dyadic_regular_continuation_right (hypothesis hcorner of cycle_power_dyadic_regular_continuation_right_of_low_corners).

Conjecture. Let t ≥ 2 and D = 2^(t+1). In a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent t+1 with exactly t+2 active classes at every vertex, suppose that for every root r with p0 - 3·2^t ≤ r ≤ p0: if p0 - r is even, the class rooted at r contains offset 1 and its offsets come in consecutive pairs (2i and 2i+1 both in or both out, i < 2^t); if p0 - r is odd, that class consists of its two endpoints only. Then the class rooted at p0+1 contains none of the offsets 2^j - 1 for 2 ≤ j ≤ t.
-/

theorem cycle_power_dyadic_regular_continuation_right_low_corners_block (t : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (t+1) (x p) =
      (Finset.range (2^(t+1))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < t+1, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(t+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(t+1)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (v : ℤ) (i : ℕ) (hi : 2 ≤ i) (hit : i ≤ t) :
    (Finset.Ico (2^(i-1)) (2^i)).sum (fun a : ℕ => (x (v-(a:ℤ)) a).toNat) ≤
      (Finset.Ico (2^(i-1)) (2^i)).sum (fun a : ℕ => (x (v-(a:ℤ)) (a-1)).toNat) := by
  have hD : 2^i ≤ 2^(t+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 ≤ 2^i := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi
  have hex := hexact i (by omega) v
  have hut : ∀ a : ℕ, a ∈ Finset.Ico (2^(i-1)) (2^i) → (x (v-(a:ℤ)) a).toNat ≤
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have hp := (cycle_power_dyadic_tight_class_parent (t+1) i (by omega) (by omega)
      (x (v-(a:ℤ))) (htight _) a ha.2).2 ha.1
    cases h : x (v-(a:ℤ)) a
    · simp
    · simp [hp h]
  have hsub : Finset.Ico (2^(i-1)) (2^i) ⊆ Finset.range (2^i) := by
    intro a ha; rw [Finset.mem_Ico] at ha; exact Finset.mem_range.mpr ha.2
  have hS : (Finset.Ico (2^(i-1)) (2^i)).sum (fun a : ℕ =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) ≤ 1 := by
    exact (Finset.sum_le_sum_of_subset (f := fun a : ℕ =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) hsub).trans hex.le
  have hU : (Finset.Ico (2^(i-1)) (2^i)).sum (fun a : ℕ => (x (v-(a:ℤ)) a).toNat) ≤
      (Finset.Ico (2^(i-1)) (2^i)).sum (fun a : ℕ =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) := Finset.sum_le_sum hut
  obtain ⟨a', ha', h1, h2⟩ := hcover (2^(t+1) - 2^i + 1) (by omega) (by omega) (v - 1)
  have ha'lt : a' + 1 < 2^i := by omega
  have hv : v - 1 - (a':ℤ) = v - ((a'+1 : ℕ):ℤ) := by push_cast; ring
  rw [hv] at h1 h2
  rcases Nat.lt_or_ge (a'+1) (2^(i-1)) with hlt | hge
  · have h2' : x (v-((a'+1:ℕ):ℤ)) (a'+1 + 2^(t+1) - 2^i) = true := by
      rw [show a'+1 + 2^(t+1) - 2^i = a' + (2^(t+1) - 2^i + 1) by omega]; exact h2
    have hp := (cycle_power_dyadic_tight_class_parent (t+1) i (by omega) (by omega)
      (x (v-((a'+1:ℕ):ℤ))) (htight _) (a'+1) ha'lt).1 hlt h2'
    have hown : (x (v-((a'+1:ℕ):ℤ)) (a'+1) && x (v-((a'+1:ℕ):ℤ)) (a'+1+2^(t+1)-2^i)).toNat = 1 := by
      rw [hp, h2']; rfl
    have hnot : a'+1 ∉ Finset.Ico (2^(i-1)) (2^i) := by
      rw [Finset.mem_Ico]; omega
    have hins : insert (a'+1) (Finset.Ico (2^(i-1)) (2^i)) ⊆ Finset.range (2^i) := by
      intro b hb; rw [Finset.mem_insert] at hb; rcases hb with rfl | hb
      · exact Finset.mem_range.mpr ha'lt
      · exact hsub hb
    have hle := Finset.sum_le_sum_of_subset (f := fun a : ℕ =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) hins
    rw [Finset.sum_insert hnot, hown, hex] at hle
    omega
  · have hw : (x (v-((a'+1:ℕ):ℤ)) (a'+1-1)).toNat = 1 := by
      rw [Nat.add_sub_cancel, h1]; rfl
    have hmem : a'+1 ∈ Finset.Ico (2^(i-1)) (2^i) := Finset.mem_Ico.mpr ⟨hge, ha'lt⟩
    have h1le := Finset.single_le_sum (f := fun a : ℕ => (x (v-(a:ℤ)) (a-1)).toNat)
        (fun _ _ => Nat.zero_le _) hmem
    omega

theorem cycle_power_dyadic_regular_continuation_right_low_corners (t : ℕ) (ht : 2 ≤ t) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (t+1) (x p) =
      (Finset.range (2^(t+1))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < t+1, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(t+1)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(t+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(t+1)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(t+1))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (t+1)+1)
    (p0 : ℤ)
    (hreg : ∀ r : ℤ, p0 - 3*2^t ≤ r → r ≤ p0 →
      ((p0 - r) % 2 = 0 → x r 1 = true ∧ ∀ i < 2^t, x r (2*i) = x r (2*i+1)) ∧
      ((p0 - r) % 2 = 1 → ∀ a, 0 < a → a < 2^(t+1) - 1 → x r a = false)) :
    ∀ j, 2 ≤ j → j ≤ t → x (p0+1) (2^j - 1) = false := by
  intro j hj2 hjt
  by_contra hne
  have hJ1 : x (p0+1) (2^j - 1) = true := by
    revert hne; cases x (p0+1) (2^j-1) <;> simp
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2^t := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = 2^j := ⟨_, rfl⟩
  have hD : (2:ℕ)^(t+1) = 2*T := by rw [hT, pow_succ]; ring
  have hJT : J ≤ T := by rw [hJ, hT]; exact Nat.pow_le_pow_right (by norm_num) hjt
  have hJ2 : J = 2 * 2^(j-1) := by
    rw [hJ, ← pow_succ']; congr 1; omega
  have hJ4 : 4 ≤ J := by
    rw [hJ]
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj2
  have hTz : ((2:ℤ))^t = (T:ℤ) := by rw [hT]; push_cast; rfl
  have hx : ∀ (q q' : ℤ) (a a' : ℕ), q = q' → a = a' → x q a = x q' a' := by
    intro q q' a a' h1 h2; rw [h1, h2]
  have hends : ∀ v : ℤ, x v 0 = true ∧ x v (2^(t+1) - 1) = true := by
    intro v
    have h := hexact 0 (by omega) v
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
      Nat.zero_add] at h
    revert h
    generalize x v 0 = u
    generalize x v (2^(t+1) - 1) = w
    cases u <;> cases w <;> simp
  -- the class at p0+1 does not contain offset J
  have hJf : x (p0+1) J = false := by
    have hrp := cycle_power_dyadic_regular_continuation_right_rank_partner t (by omega) x hexact
      p0 hreg j (by omega) hjt
    rcases Nat.lt_or_ge j t with hlt | hge
    · cases hc : x (p0+1) J
      · rfl
      · have hJlt : J < 2^(j+1) := by rw [pow_succ]; omega
        have hp := (cycle_power_dyadic_tight_class_parent (t+1) (j+1) (by omega) (by omega)
          (x (p0+1)) (htight _) J hJlt).2 (by rw [Nat.add_sub_cancel, hJ]) hc
        rw [hx (p0+1) (p0+1) (J + 2^(t+1) - 2^(j+1)) (2^(t+1) - 2^j) rfl
          (by rw [pow_succ, ← hJ]; omega), hrp] at hp
        exact absurd hp (by decide)
    · have hjt' : j = t := by omega
      have hJT' : J = T := by rw [hJ, hT, hjt']
      have e : (2:ℕ)^(t+1) - 2^j = J := by rw [← hJ, hD]; omega
      rw [e] at hrp; exact hrp
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = p0 + J + 1 := ⟨_, rfl⟩
  -- the stretch terms of the two counts agree
  have hM : ∀ a : ℕ, a ∈ Finset.Ico (J+1) (2^(t+1)) →
      (x (v-(a:ℤ)) a).toNat = (x (v-(a:ℤ)) (a-1)).toNat := by
    intro a ha
    rw [Finset.mem_Ico] at ha
    have hr := hreg (v - (a:ℤ)) (by rw [hTz, hv]; omega) (by rw [hv]; omega)
    rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
    · rw [hr.2 (by rw [hv]; omega) a (by omega) (by omega),
        hr.2 (by rw [hv]; omega) (a-1) (by omega) (by omega)]
    · have hp := (hr.1 (by rw [hv]; omega)).2 ((a-1)/2) (by omega)
      rw [hx _ _ (a-1) (2*((a-1)/2)) rfl (by omega), hp]
      exact congrArg Bool.toNat (hx _ _ _ _ rfl (by omega))
  have hMs := Finset.sum_congr rfl hM
  -- count at v
  have hc1 := hcount v
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    ← Finset.sum_Ico_consecutive _ (show 0+1 ≤ J by omega) (show J ≤ 2^(t+1) by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show J < 2^(t+1) by omega), hMs] at hc1
  have u0 : (x (v - ((0:ℕ):ℤ)) 0).toNat = 1 := by
    rw [hx _ v 0 0 (by simp) rfl, (hends v).1]; rfl
  have uJ : (x (v - ((J:ℕ):ℤ)) J).toNat = 0 := by
    rw [hx _ (p0+1) J J (by rw [hv]; ring) rfl, hJf]; rfl
  rw [u0, uJ, show (0:ℕ)+1 = 1 from rfl] at hc1
  -- count at v - 1, reindexed
  have hc0 := hcount (v - 1)
  have hre : (Finset.range (2^(t+1))).sum (fun a => (x (v - 1 - (a:ℤ)) a).toNat) =
      (Finset.Ico 1 (2^(t+1)+1)).sum (fun a : ℕ => (x (v - (a:ℤ)) (a-1)).toNat) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg Bool.toNat (hx _ _ _ _ (by push_cast; ring) (by omega))
  rw [hre, Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
    ← Finset.sum_Ico_consecutive _ (show 1+1 ≤ J by omega) (show J ≤ 2^(t+1) by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show J < 2^(t+1) by omega)] at hc0
  have w1 : (x (v - ((1:ℕ):ℤ)) (1-1)).toNat = 1 := by
    rw [hx _ (v-1) (1-1) 0 (by simp) rfl, (hends _).1]; rfl
  have wJ : (x (v - ((J:ℕ):ℤ)) (J-1)).toNat = 1 := by
    rw [hx _ (p0+1) (J-1) (2^j-1) (by rw [hv]; ring) (by rw [hJ]), hJ1]; rfl
  have wD : (x (v - ((2^(t+1):ℕ):ℤ)) (2^(t+1)-1)).toNat = 1 := by
    rw [(hends _).2]; rfl
  rw [w1, wJ, wD, show (1:ℕ)+1 = 2 from rfl] at hc0
  -- block bound
  have key : ∀ b, 1 ≤ b → b ≤ j →
      (Finset.Ico 1 (2^b)).sum (fun a : ℕ => (x (v-(a:ℤ)) a).toNat) ≤
        1 + (Finset.Ico 2 (2^b)).sum (fun a : ℕ => (x (v-(a:ℤ)) (a-1)).toNat) := by
    intro b hb1 hbj
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_ge b 1 with h | h
      · have hb0 : b = 0 := by omega
        subst hb0
        simp only [zero_add, pow_one, Finset.Ico_self, Finset.sum_empty, add_zero]
        rw [Finset.sum_eq_sum_Ico_succ_bot (by norm_num), Finset.Ico_self, Finset.sum_empty]
        cases x (v - ((1:ℕ):ℤ)) 1 <;> simp
      · have h2b : 2 ≤ 2^b := by
          calc 2 = 2^1 := by norm_num
            _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) h
        have hbb : 2^b ≤ 2^(b+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hblk := cycle_power_dyadic_regular_continuation_right_low_corners_block t x htight
          hexact hcover v (b+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hblk
        rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 2^b by omega) hbb,
          ← Finset.sum_Ico_consecutive _ h2b hbb]
        have := ih h (by omega)
        omega
  have hk := key j (by omega) le_rfl
  rw [← hJ] at hk
  omega
