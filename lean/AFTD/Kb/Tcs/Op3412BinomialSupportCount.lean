import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412CountViaSupports
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3412_binomial_support_count

Topic: combinatorics   Node: 4361a275665a

Provenance: helper lemma. OP-3412. General support form of the finite bound. Adapted from the finite-difference lemmas of op3412_rank_paths_binomial and op3412_interval_count. Experiment 82306 verified the identity numerically.

Let T be any tournament on Fin n, c a Boolean vertex colouring, m a positive integer and F a finite family of m-element subsets. Suppose every X in F admits some choice b of colour for an additional source such that after reversing arcs between opposite colours, the skew tournament matrix on X, including the source exactly when m is even, has a strictly positive vector in its kernel. Then the size of F is at most choose(floor((n+m)/2),m) + choose(floor((n+m−1)/2),m).
-/

namespace AltExact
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


theorem sign_zero (m : ℕ) (z : ℤ) (hm : 1 ≤ m) :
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

theorem interval_sum {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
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



theorem binom_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (m : ℕ) (hm : 1 ≤ m)
    (R : Bool → Finset ι → Finset ι → Prop)
    (hu : ∀ Y : Finset ι, Y.Nonempty → ∃! p : Bool × Finset ι, R p.1 p.2 Y)
    (he : ∀ b X, R b X ∅ ↔ X = ∅ ∧ Even m)
    (hp : ∀ b X, R b X X → (Even m ↔ Even X.card))
    (hz : ∀ b X, R b X X → ∃ Z, X ⊆ Z ∧ ∀ Y, R b X Y ↔ X ⊆ Y ∧ Y ⊆ Z)
    (hs : ∀ b X Y, R b X Y → R b X X)
    (hf : ∀ X ∈ F, X.card = m ∧ ∃ b, R b X X) :
    (F.card : ℤ) ≤ pascal_diff m 0 (Fintype.card ι) := by
  classical
  let v (Y : Finset ι) := pascal_diff m Y.card ((Y.card : ℤ) - Fintype.card ι)
  let Q (p : Bool × Finset ι) := ∑ Y : Finset ι, if R p.1 p.2 Y then v Y else 0
  have hall : (∑ Y, v Y) = pascal_diff m 0 (Fintype.card ι) := by
    have h := interval_sum m (∅ : Finset ι) Finset.univ (Finset.empty_subset _)
    simpa [v, two_mul] using h
  have hpoint (Y : Finset ι) :
      (∑ p : Bool × Finset ι, if R p.1 p.2 Y then v Y else 0) =
        v Y + (if Y = ∅ then pascal_diff m 0 (Fintype.card ι) else 0) := by
    by_cases hy : Y = ∅
    · subst Y
      have hv : v ∅ = (-1 : ℤ)^m * pascal_diff m 0 (Fintype.card ι) := by
        simpa [v] using sign_zero m (Fintype.card ι) hm
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      by_cases em : Even m
      · simp [he, em, hv, em.neg_one_pow]
      · simp [he, em, hv, (Nat.not_even_iff_odd.mp em).neg_one_pow]
    · obtain ⟨p, hr, huniq⟩ := hu Y (Finset.nonempty_iff_ne_empty.mpr hy)
      rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
      · rw [if_pos hr, if_neg hy, add_zero]
      · intro q _ hq
        exact if_neg (fun h => hq (huniq q h))
  have htotal : (∑ p, Q p) = 2 * pascal_diff m 0 (Fintype.card ι) := by
    dsimp only [Q]
    rw [Finset.sum_comm]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, hall]
    simp [two_mul]
  have hlow (b : Bool) (X : Finset ι) :
      (if R b X X ∧ X.card = m then (2 : ℤ) else 0) ≤ Q (b, X) := by
    by_cases hr : R b X X
    · obtain ⟨Z, hxz, hY⟩ := hz b X hr
      have hq : Q (b, X) =
          pascal_diff m X.card (2 * (Z.card : ℤ) - X.card - Fintype.card ι) := by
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
  have hsum : (∑ _X ∈ F, (2 : ℤ)) ≤ 2 * pascal_diff m 0 (Fintype.card ι) := by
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

  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith only [hsum]

end AltExact

theorem op3412_binomial_support_count {n m : ℕ} (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool)
    (F : Finset (Finset (Fin n)))
    (hf : ∀ X ∈ F, X.card = m ∧ ∃ b, AltGame.Good (AltGame.sw T c b) (AltGame.liftS m X)) :
    F.card ≤ ((n+m)/2).choose m + ((n+m-1)/2).choose m := by
  have hmem (X : Finset (Fin n)) (hx : X ∈ F) :
      X.card = m ∧ ∃ b, AltGame.family m T c b X X := by
    obtain ⟨hh,b,w,hw⟩ := hf X hx
    refine ⟨hh,?_⟩
    by_cases he : Even m
    · exact ⟨b,Or.inl he,AltGame.self ⟨w,hw⟩⟩
    · have hn : none ∉ AltGame.liftS m X := by simp [he]
      exact ⟨false,Or.inr rfl,AltGame.self ⟨w,(AltGame.sameKer T c b hn w).mp hw⟩⟩
  have h := AltExact.binom_count F m hm (AltGame.family m T c)
    (AltGame.uniq m T ht c) (AltGame.empty_family m T c)
    (AltGame.parity_family m T ht c) (AltGame.zone m T c)
    (fun b X Y h => ⟨h.1,AltGame.self h.2.1⟩) hmem
  rw [Fintype.card_fin, AltExact.pascal_zero m n hm] at h
  exact_mod_cast h
