import AFTD.Prelude
import AFTD.Kb.Tcs.HittingWeight
import AFTD.Kb.Tcs.MinimalHittingSets
import AFTD.Kb.Tcs.C

/-!
# hitting_weight_adjoin_le

Topic: graphs   Node: ce7062d34a8f

Provenance: formalization of a published result. Source: arXiv:2612.00371, Lemma 7.9

For any natural number s with 1 ≤ s, any finite family A of sets of cardinality s, and any finite set D with D.card ≤ s, adjoining D does not increase the hitting weight: hitting_weight s (insert D A) ≤ hitting_weight s A.
-/

open Finset

lemma hitting_weight_adjoin_le_exists_subset {α : Type*} [DecidableEq α] {A : Finset (Finset α)} {T' : Finset α}
    (hT' : ∀ S ∈ A, (T' ∩ S).Nonempty) :
    ∃ Q ∈ minimal_hitting_sets A, Q ⊆ T' := by
  let T0 := T' ∩ A.biUnion id
  have hT0_sub : T0 ⊆ A.biUnion id := inter_subset_right
  have hT0_hit : ∀ S ∈ A, (T0 ∩ S).Nonempty := by
    intro S hS
    rcases hT' S hS with ⟨x, hx⟩
    rw [mem_inter] at hx
    refine ⟨x, ?_⟩
    rw [mem_inter]
    refine ⟨mem_inter.mpr ⟨hx.1, ?_⟩, hx.2⟩
    rw [mem_biUnion]
    exact ⟨S, hS, hx.2⟩
  let H := T0.powerset.filter (fun U => ∀ S ∈ A, (U ∩ S).Nonempty)
  have hH_nonempty : H.Nonempty := by
    refine ⟨T0, ?_⟩
    rw [mem_filter, mem_powerset]
    exact ⟨subset_rfl, hT0_hit⟩
  rcases exists_min_image H card hH_nonempty with ⟨Q, hQ_in_H, hQ_min⟩
  rw [mem_filter, mem_powerset] at hQ_in_H
  rcases hQ_in_H with ⟨hQ_sub_T0, hQ_hit⟩
  refine ⟨Q, ?_, hQ_sub_T0.trans inter_subset_left⟩
  rw [minimal_hitting_sets, mem_filter, mem_powerset]
  refine ⟨hQ_sub_T0.trans hT0_sub, hQ_hit, ?_⟩
  intro S hS hS_hit
  rw [mem_ssubsets] at hS
  have hS_sub_T0 : S ⊆ T0 := hS.1.trans hQ_sub_T0
  have hS_in_H : S ∈ H := by
    rw [mem_filter, mem_powerset]
    exact ⟨hS_sub_T0, hS_hit⟩
  have := hQ_min S hS_in_H
  have := card_lt_card hS
  omega

lemma hitting_weight_adjoin_le_cases {α : Type*} [DecidableEq α] {A : Finset (Finset α)} {D : Finset α} {T' : Finset α}
    (hT' : T' ∈ minimal_hitting_sets (insert D A)) :
    (T' ∈ minimal_hitting_sets A ∧ (T' ∩ D).Nonempty) ∨
    (T' ∉ minimal_hitting_sets A ∧ ∃ Q ∈ minimal_hitting_sets A, Q ∩ D = ∅ ∧ ∃ c ∈ D, T' = insert c Q ∧ c ∉ Q) := by
  have hT'_copy := hT'
  rw [minimal_hitting_sets, mem_filter, mem_powerset] at hT'
  rcases hT' with ⟨hT'_sub, hT'_hit, hT'_min⟩
  have hT'_hitA : ∀ S ∈ A, (T' ∩ S).Nonempty := by
    intro S hS
    exact hT'_hit S (mem_insert_of_mem hS)
  have hT'_hitD : (T' ∩ D).Nonempty :=
    hT'_hit D (mem_insert_self D A)
  by_cases hT'_inA : T' ∈ minimal_hitting_sets A
  · exact Or.inl ⟨hT'_inA, hT'_hitD⟩
  · right
    refine ⟨hT'_inA, ?_⟩
    rcases hitting_weight_adjoin_le_exists_subset hT'_hitA with ⟨Q, hQ_mhs, hQ_sub⟩
    have hQ_ssub : Q ⊂ T' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hQ_sub, ?_⟩
      rintro rfl
      exact hT'_inA hQ_mhs
    have hQ_disj : Q ∩ D = ∅ := by
      by_contra hc
      have hc' : (Q ∩ D).Nonempty := Finset.nonempty_iff_ne_empty.mpr hc
      have hQ_hit_all : ∀ S ∈ insert D A, (Q ∩ S).Nonempty := by
        intro S hS
        rw [mem_insert] at hS
        rcases hS with rfl | hS
        · exact hc'
        · rw [minimal_hitting_sets, mem_filter] at hQ_mhs
          exact hQ_mhs.2.1 S hS
      have := hT'_min Q (mem_ssubsets.mpr hQ_ssub)
      exact this hQ_hit_all
    rcases hT'_hitD with ⟨c, hc⟩
    rw [mem_inter] at hc
    have hcQ : c ∉ Q := by
      intro hcQ
      have : c ∈ Q ∩ D := mem_inter.mpr ⟨hcQ, hc.2⟩
      rw [hQ_disj] at this
      exact notMem_empty c this
    have h_ins_sub : insert c Q ⊆ T' := insert_subset hc.1 hQ_sub
    have h_ins_hit : ∀ S ∈ insert D A, ((insert c Q) ∩ S).Nonempty := by
      intro S hS
      rw [mem_insert] at hS
      rcases hS with rfl | hS
      · refine ⟨c, ?_⟩
        rw [mem_inter]
        exact ⟨mem_insert_self c Q, hc.2⟩
      · rw [minimal_hitting_sets, mem_filter] at hQ_mhs
        rcases hQ_mhs.2.1 S hS with ⟨x, hx⟩
        rw [mem_inter] at hx
        refine ⟨x, ?_⟩
        rw [mem_inter]
        exact ⟨mem_insert_of_mem hx.1, hx.2⟩
    have h_ins_eq : insert c Q = T' := by
      by_contra hc_ne
      have h_ssub : insert c Q ⊂ T' := Finset.ssubset_iff_subset_ne.mpr ⟨h_ins_sub, hc_ne⟩
      have := hT'_min (insert c Q) (mem_ssubsets.mpr h_ssub)
      exact this h_ins_hit
    exact ⟨Q, hQ_mhs, hQ_disj, c, hc.2, h_ins_eq.symm, hcQ⟩

lemma hitting_weight_adjoin_le_inj {α : Type*} [DecidableEq α] {D : Finset α} {H0 : Finset (Finset α)}
    (hH0 : ∀ Q ∈ H0, Q ∩ D = ∅) :
    Set.InjOn (fun (p : Finset α × α) => insert p.2 p.1) (↑(H0 ×ˢ D) : Set (Finset α × α)) := by
  rintro ⟨Q1, c1⟩ h1 ⟨Q2, c2⟩ h2 (heq : insert c1 Q1 = insert c2 Q2)
  rw [coe_product, Set.mem_prod, mem_coe, mem_coe] at h1 h2
  rcases h1 with ⟨hQ1, hc1⟩
  rcases h2 with ⟨hQ2, hc2⟩
  have hQ1_disj := hH0 Q1 hQ1
  have hQ2_disj := hH0 Q2 hQ2
  have h_inter1 : (insert c1 Q1) ∩ D = {c1} := by
    rw [insert_inter_of_mem hc1, hQ1_disj, insert_empty]
  have h_inter2 : (insert c2 Q2) ∩ D = {c2} := by
    rw [insert_inter_of_mem hc2, hQ2_disj, insert_empty]
  have hc12 : ({c1} : Finset α) = {c2} := by
    rw [← h_inter1, heq, h_inter2]
  have hc_eq : c1 = c2 := by
    have : c1 ∈ ({c2} : Finset α) := by rw [← hc12]; exact mem_singleton_self c1
    exact mem_singleton.mp this
  subst hc_eq
  have h_diff1 : (insert c1 Q1) \ D = Q1 := by
    ext x
    rw [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxD⟩
      · contradiction
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      intro hxD
      have : x ∈ Q1 ∩ D := mem_inter.mpr ⟨hx, hxD⟩
      rw [hQ1_disj] at this
      exact notMem_empty x this
  have h_diff2 : (insert c1 Q2) \ D = Q2 := by
    ext x
    rw [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hxD⟩
      · contradiction
      · exact hx
    · intro hx
      refine ⟨Or.inr hx, ?_⟩
      intro hxD
      have : x ∈ Q2 ∩ D := mem_inter.mpr ⟨hx, hxD⟩
      rw [hQ2_disj] at this
      exact notMem_empty x this
  have hQ_eq : Q1 = Q2 := by
    rw [← h_diff1, heq, h_diff2]
  exact Prod.ext hQ_eq rfl

/-- Adjoining an additional list does not increase the total minimal hitting set weight (Lemma 7.9). -/
theorem hitting_weight_adjoin_le {α : Type*} [DecidableEq α]
    (s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Finset α)) (hA : ∀ S ∈ A, S.card = s)
    (D : Finset α) (hD : D.card ≤ s) :
    hitting_weight s (insert D A) ≤ hitting_weight s A := by
  have _ := hA
  have hs0_le : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hs0_lt : (0 : ℝ) < (s : ℝ) := by positivity
  have hs0_ne : (s : ℝ) ≠ 0 := ne_of_gt hs0_lt
  let w : Finset α → ℝ := fun T => (s : ℝ) ^ (- (T.card : ℤ))
  have hw_nonneg : ∀ T, 0 ≤ w T := fun T => zpow_nonneg hs0_le (- (T.card : ℤ))
  let M := minimal_hitting_sets (insert D A)
  let H := minimal_hitting_sets A
  let M1 := M.filter (fun T => T ∈ H)
  let M2 := M.filter (fun T => T ∉ H)
  let H1 := H.filter (fun T => (T ∩ D).Nonempty)
  let H0 := H.filter (fun T => ¬ (T ∩ D).Nonempty)
  have hM_split : hitting_weight s (insert D A) = (∑ T ∈ M1, w T) + (∑ T ∈ M2, w T) := by
    dsimp [hitting_weight, M, M1, M2]
    exact (sum_filter_add_sum_filter_not (minimal_hitting_sets (insert D A)) (fun T => T ∈ H) w).symm
  have hH_split : hitting_weight s A = (∑ T ∈ H1, w T) + (∑ T ∈ H0, w T) := by
    dsimp [hitting_weight, H, H1, H0]
    exact (sum_filter_add_sum_filter_not (minimal_hitting_sets A) (fun T => (T ∩ D).Nonempty) w).symm
  have hM1_sub : M1 ⊆ H1 := by
    intro T hT
    rw [mem_filter] at hT ⊢
    refine ⟨hT.2, ?_⟩
    rcases hitting_weight_adjoin_le_cases hT.1 with ⟨_, hTD⟩ | ⟨h_not, _⟩
    · exact hTD
    · exact (h_not hT.2).elim
  have hM1_le : (∑ T ∈ M1, w T) ≤ (∑ T ∈ H1, w T) :=
    sum_le_sum_of_subset_of_nonneg hM1_sub (fun T _ _ => hw_nonneg T)
  have hH0_disj : ∀ Q ∈ H0, Q ∩ D = ∅ := by
    intro Q hQ
    rw [mem_filter] at hQ
    exact not_nonempty_iff_eq_empty.mp hQ.2
  let f : Finset α × α → Finset α := fun p => insert p.2 p.1
  have hM2_sub : M2 ⊆ (H0 ×ˢ D).image f := by
    intro T hT
    rw [mem_filter] at hT
    rcases hitting_weight_adjoin_le_cases hT.1 with ⟨h_in, _⟩ | ⟨_, Q, hQ_mhs, hQ_disj, c, hcD, rfl, hcQ⟩
    · exact (hT.2 h_in).elim
    · rw [mem_image]
      refine ⟨(Q, c), ?_, rfl⟩
      rw [mem_product]
      refine ⟨?_, hcD⟩
      rw [mem_filter]
      refine ⟨hQ_mhs, ?_⟩
      exact not_nonempty_iff_eq_empty.mpr hQ_disj
  have h_inj : Set.InjOn f (↑(H0 ×ˢ D) : Set (Finset α × α)) :=
    hitting_weight_adjoin_le_inj hH0_disj
  have hM2_le_image : (∑ T ∈ M2, w T) ≤ ∑ T ∈ (H0 ×ˢ D).image f, w T :=
    sum_le_sum_of_subset_of_nonneg hM2_sub (fun T _ _ => hw_nonneg T)
  have h_image_eq : (∑ T ∈ (H0 ×ˢ D).image f, w T) = ∑ p ∈ H0 ×ˢ D, w (f p) :=
    sum_image h_inj
  have h_card_eq : ∀ p ∈ H0 ×ˢ D, (f p).card = p.1.card + 1 := by
    intro p hp
    rw [mem_product] at hp
    have h_disj := hH0_disj p.1 hp.1
    have hp2_not : p.2 ∉ p.1 := by
      intro hc
      have : p.2 ∈ p.1 ∩ D := mem_inter.mpr ⟨hc, hp.2⟩
      rw [h_disj] at this
      exact notMem_empty p.2 this
    dsimp [f]
    exact card_insert_of_notMem hp2_not
  have h_w_eq : ∀ p ∈ H0 ×ˢ D, w (f p) = (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹ := by
    intro p hp
    dsimp [w]
    rw [h_card_eq p hp]
    push_cast
    have : -((p.1.card : ℤ) + 1) = (- (p.1.card : ℤ)) + (-1) := by omega
    rw [this, zpow_add₀ hs0_ne, zpow_neg_one]
  have h_sum_prod_eq : (∑ p ∈ H0 ×ˢ D, w (f p)) = ∑ p ∈ H0 ×ˢ D, (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹ :=
    sum_congr rfl h_w_eq
  have h_prod_factor : (∑ p ∈ H0 ×ˢ D, (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹) =
      (D.card : ℝ) * (s : ℝ)⁻¹ * ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) := by
    rw [sum_product]
    have h1 : ∀ Q ∈ H0, ∑ c ∈ D, (s : ℝ) ^ (- (Q.card : ℤ)) * (s : ℝ)⁻¹ =
        ((s : ℝ) ^ (- (Q.card : ℤ))) * ((D.card : ℝ) * (s : ℝ)⁻¹) := by
      intro Q _
      rw [sum_const, nsmul_eq_mul]
      rw [mul_comm (D.card : ℝ)]
      rw [mul_assoc]
      rw [mul_comm (s : ℝ)⁻¹]
    rw [sum_congr rfl h1]
    rw [← sum_mul]
    rw [mul_comm]
  have h_factor_le : (D.card : ℝ) * (s : ℝ)⁻¹ ≤ 1 := by
    rw [mul_comm, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr hD) hs0_le
  have h_H0_sum_nonneg : 0 ≤ ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) :=
    sum_nonneg (fun Q _ => hw_nonneg Q)
  have hM2_le : (∑ T ∈ M2, w T) ≤ ∑ Q ∈ H0, w Q := by
    calc (∑ T ∈ M2, w T)
      _ ≤ ∑ T ∈ (H0 ×ˢ D).image f, w T := hM2_le_image
      _ = ∑ p ∈ H0 ×ˢ D, w (f p) := h_image_eq
      _ = ∑ p ∈ H0 ×ˢ D, (s : ℝ) ^ (- (p.1.card : ℤ)) * (s : ℝ)⁻¹ := h_sum_prod_eq
      _ = (D.card : ℝ) * (s : ℝ)⁻¹ * ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) := h_prod_factor
      _ ≤ 1 * ∑ Q ∈ H0, (s : ℝ) ^ (- (Q.card : ℤ)) := mul_le_mul_of_nonneg_right h_factor_le h_H0_sum_nonneg
      _ = ∑ Q ∈ H0, w Q := by dsimp [w]; rw [one_mul]
  rw [hM_split, hH_split]
  exact add_le_add hM1_le hM2_le
