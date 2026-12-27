import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412DiffBound
import AFTD.Kb.Tcs.Op3412Diff
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3412_interval_count

Topic: combinatorics   Node: 817bec435326

Provenance: helper lemma. OP-3412, arXiv:2612.14000 Question 9.2(b). The positive support method, experiment 82256.

Let F be a family of m-subsets of a finite type, m positive. Suppose a relation indexed by a Boolean and a lower set X partitions all nonempty subsets into intervals, counting the empty subset twice for even m and zero times for odd m. All nonempty intervals start at X with the parity of m. If each member of F starts some interval, then 2^(m−1) m! |F| is at most the ground size to the power m.
-/

namespace AltGame

private theorem diff_powerset {ι : Type} [DecidableEq ι]
    (m k : ℕ) (z : ℤ) (S : Finset ι) :
    (∑ T ∈ S.powerset, op3412_diff m (k + T.card) (z + T.card)) =
      op3412_diff m k (z + 2 * S.card) := by
  induction S using Finset.induction_on generalizing z with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    calc
      _ = ∑ T ∈ S.powerset, op3412_diff m (k + T.card) (z + 2 + T.card) := by
        refine Finset.sum_congr rfl ?_
        intro T hT
        have hat : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one,
          ← Nat.add_assoc k T.card 1, op3412_diff,
          show z + ((T.card : ℤ) + 1) + 1 = z + 2 + T.card by ring,
          show z + ((T.card : ℤ) + 1) - 1 = z + T.card by ring]
        omega
      _ = _ := by
        rw [ih (z + 2), Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        congr 1
        ring

theorem interval_sum {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (X Z : Finset ι) (hx : X ⊆ Z) :
    (∑ Y : Finset ι, if X ⊆ Y ∧ Y ⊆ Z then
      op3412_diff m Y.card ((Y.card : ℤ) - Fintype.card ι) else 0) =
      op3412_diff m X.card (2 * (Z.card : ℤ) - X.card - Fintype.card ι) := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ T ∈ (Z \ X).powerset, op3412_diff m (X.card + T.card)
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

private theorem diff_reflection (m k : ℕ) (z : ℤ) :
    op3412_diff m k (-z) = (-1 : ℤ) ^ (m + k) * op3412_diff m k z := by
  induction k generalizing z with
  | zero => rw [Nat.add_zero, op3412_diff, op3412_diff, ← mul_pow, neg_one_mul]
  | succ k ih =>
    simp only [op3412_diff]
    rw [show -z + 1 = -(z - 1) by ring, show -z - 1 = -(z + 1) by ring,
      ih, ih, ← Nat.add_assoc m k 1, pow_succ]
    ring

theorem charge_bound (m k : ℕ) (z : ℤ) (h : Even m ↔ Even k) :
    (if k = m then 2 ^ m * (m.factorial : ℤ) else 0) ≤ op3412_diff m k z := by
  have hb := op3412_diff_bound m k z
  rw [diff_reflection, (Nat.even_add.mpr h).neg_one_pow, one_mul, pow_succ] at hb
  by_cases he : k = m
  · rw [if_pos he] at hb ⊢
    linarith only [hb]
  · rw [if_neg he] at hb ⊢
    omega

end AltGame

open AltGame

theorem op3412_interval_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (m : ℕ) (hm : 1 ≤ m)
    (R : Bool → Finset ι → Finset ι → Prop)
    (hu : ∀ Y : Finset ι, Y.Nonempty → ∃! p : Bool × Finset ι, R p.1 p.2 Y)
    (he : ∀ b X, R b X ∅ ↔ X = ∅ ∧ Even m)
    (hp : ∀ b X, R b X X → (Even m ↔ Even X.card))
    (hz : ∀ b X, R b X X → ∃ Z, X ⊆ Z ∧ ∀ Y, R b X Y ↔ X ⊆ Y ∧ Y ⊆ Z)
    (hs : ∀ b X Y, R b X Y → R b X X)
    (hf : ∀ X ∈ F, X.card = m ∧ ∃ b, R b X X) :
    2 ^ (m - 1) * m.factorial * F.card ≤ (Fintype.card ι) ^ m := by
  classical
  let v (Y : Finset ι) := op3412_diff m Y.card ((Y.card : ℤ) - Fintype.card ι)
  let Q (p : Bool × Finset ι) := ∑ Y : Finset ι, if R p.1 p.2 Y then v Y else 0
  have hall : (∑ Y, v Y) = (Fintype.card ι : ℤ) ^ m := by
    have h := interval_sum m (∅ : Finset ι) Finset.univ (Finset.empty_subset _)
    simpa [v, op3412_diff, two_mul] using h
  have hpoint (Y : Finset ι) :
      (∑ p : Bool × Finset ι, if R p.1 p.2 Y then v Y else 0) =
        v Y + (if Y = ∅ then (Fintype.card ι : ℤ) ^ m else 0) := by
    by_cases hy : Y = ∅
    · subst Y
      have hv : v ∅ = (-(Fintype.card ι : ℤ)) ^ m := by simp [v, op3412_diff]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      by_cases em : Even m
      · simp [he, em, hv, em.neg_pow]
      · simp [he, em, hv, (Nat.not_even_iff_odd.mp em).neg_pow]
    · obtain ⟨p, hr, huniq⟩ := hu Y (Finset.nonempty_iff_ne_empty.mpr hy)
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
      · rw [if_pos hr, if_neg hy, add_zero]
      · intro q _ hq
        exact if_neg (fun h => hq (huniq q h))
  have htotal : (∑ p, Q p) = 2 * (Fintype.card ι : ℤ) ^ m := by
    dsimp only [Q]
    rw [Finset.sum_comm]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, hall]
    simp [two_mul]
  have hlow (b : Bool) (X : Finset ι) :
      (if R b X X ∧ X.card = m then 2 ^ m * (m.factorial : ℤ) else 0) ≤ Q (b, X) := by
    by_cases hr : R b X X
    · obtain ⟨Z, hxz, hY⟩ := hz b X hr
      have hq : Q (b, X) =
          op3412_diff m X.card (2 * (Z.card : ℤ) - X.card - Fintype.card ι) := by
        dsimp only [Q, v]
        simp_rw [hY]
        exact interval_sum m X Z hxz
      rw [hq]
      simpa only [hr, true_and] using
        charge_bound m X.card (2 * (Z.card : ℤ) - X.card - Fintype.card ι) (hp b X hr)
    · have hnone (Y : Finset ι) : ¬ R b X Y := fun h => hr (hs b X Y h)
      simp [Q, hr, hnone]
  have hnn (b : Bool) (X : Finset ι) : 0 ≤ Q (b, X) := by
    refine le_trans ?_ (hlow b X)
    split <;> positivity
  have hsum : (∑ _X ∈ F, 2 ^ m * (m.factorial : ℤ)) ≤ 2 * (Fintype.card ι : ℤ) ^ m := by
    rw [← htotal, Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ X ∈ F, ∑ b : Bool, Q (b, X) := by
        refine Finset.sum_le_sum ?_
        intro X hX
        obtain ⟨hc, b, hb⟩ := hf X hX
        have h := hlow b X
        rw [if_pos (And.intro hb hc)] at h
        exact h.trans (Finset.single_le_sum (f := fun c => Q (c, X))
          (fun c _ => hnn c X) (Finset.mem_univ b))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        (fun X _ _ => Finset.sum_nonneg (fun b _ => hnn b X))
  have htwo : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [Finset.sum_const, nsmul_eq_mul, htwo] at hsum
  have hfinal : (2 : ℤ) ^ (m - 1) * m.factorial * F.card ≤ (Fintype.card ι : ℤ) ^ m := by
    linarith only [hsum]
  exact_mod_cast hfinal
