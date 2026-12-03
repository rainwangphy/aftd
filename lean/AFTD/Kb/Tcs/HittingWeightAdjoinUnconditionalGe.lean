import AFTD.Prelude
import AFTD.Kb.Tcs.HittingWeight
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# hitting_weight_adjoin_unconditional_ge

Topic: graphs   Node: 69c446baf7f7

Provenance: formalization of a published result. Source: arXiv:2612.00371, Lemma 7.9

For any natural number s with 1 ≤ s, any finite family A of sets of cardinality s, and any finite set D with 0 < D.card and D.card ≤ s, letting t : ℝ = (D.card : ℝ) / (s : ℝ), adjoining D satisfies hitting_weight s (insert D A) ≥ (t / (1 + t - 1 / (s : ℝ))) * hitting_weight s A.
-/

open Finset

lemma hitting_weight_adjoin_unconditional_ge_aux1 {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (T : Finset α) :
    T ∈ minimal_hitting_sets F ↔ T ⊆ F.biUnion id ∧ (∀ L ∈ F, (T ∩ L).Nonempty) ∧
      ∀ S ∈ T.ssubsets, ¬ ∀ L ∈ F, (S ∩ L).Nonempty := by
  unfold minimal_hitting_sets
  simp only [mem_filter, mem_powerset]

lemma hitting_weight_adjoin_unconditional_ge_aux2 {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {T : Finset α} (hT : T ∈ minimal_hitting_sets F) :
    ∀ L ∈ F, (T ∩ L).Nonempty := ((hitting_weight_adjoin_unconditional_ge_aux1 F T).1 hT).2.1

lemma hitting_weight_adjoin_unconditional_ge_aux3 {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {T : Finset α} (hT : T ∈ minimal_hitting_sets F) :
    T ⊆ F.biUnion id := ((hitting_weight_adjoin_unconditional_ge_aux1 F T).1 hT).1

lemma hitting_weight_adjoin_unconditional_ge_aux5 {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {T : Finset α} (hT : T ∈ minimal_hitting_sets F) {S : Finset α}
    (hS : S ⊆ T) (hhit : ∀ L ∈ F, (S ∩ L).Nonempty) : S = T := by
  by_contra hne
  exact ((hitting_weight_adjoin_unconditional_ge_aux1 F T).1 hT).2.2 S
    (mem_ssubsets.2 (Finset.ssubset_iff_subset_ne.2 ⟨hS, hne⟩)) hhit

lemma hitting_weight_adjoin_unconditional_ge_aux6 {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) :
    ∀ (S : Finset α), S ⊆ F.biUnion id → (∀ L ∈ F, (S ∩ L).Nonempty) →
      ∃ T, T ⊆ S ∧ T ∈ minimal_hitting_sets F := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hhit
    by_cases h : ∀ X ∈ S.ssubsets, ¬ ∀ L ∈ F, (X ∩ L).Nonempty
    · exact ⟨S, subset_rfl, (hitting_weight_adjoin_unconditional_ge_aux1 F S).2 ⟨hS, hhit, h⟩⟩
    · push Not at h
      obtain ⟨X, hX, hXhit⟩ := h
      have hXS : X ⊆ S := (mem_ssubsets.1 hX).subset
      obtain ⟨T, hTX, hT⟩ := ih X (mem_ssubsets.1 hX) (hXS.trans hS) hXhit
      exact ⟨T, hTX.trans hXS, hT⟩

lemma hitting_weight_adjoin_unconditional_ge_aux7 {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) {S : Finset α} (hhit : ∀ L ∈ F, (S ∩ L).Nonempty) :
    ∃ T, T ⊆ S ∧ T ∈ minimal_hitting_sets F := by
  have h1 : ∀ L ∈ F, ((S ∩ F.biUnion id) ∩ L).Nonempty := by
    intro L hL
    obtain ⟨x, hx⟩ := hhit L hL
    rw [mem_inter] at hx
    exact ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1, mem_biUnion.2 ⟨L, hL, hx.2⟩⟩, hx.2⟩⟩
  obtain ⟨T, hT, hTm⟩ :=
    hitting_weight_adjoin_unconditional_ge_aux6 F (S ∩ F.biUnion id) inter_subset_right h1
  exact ⟨T, hT.trans inter_subset_left, hTm⟩

lemma hitting_weight_adjoin_unconditional_ge_aux8 {α : Type*} [DecidableEq α] (s : ℕ) (hs : 1 ≤ s)
    (F : Finset (Finset α)) (hF : ∀ L ∈ F, L.card = s) :
    ∀ (C : Finset α), C ⊆ F.biUnion id →
      ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
        (s : ℝ) ^ ((C.card : ℤ) - (T.card : ℤ)) ≤ 1 := by
  classical
  have hspos : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hsne : (s:ℝ) ≠ 0 := ne_of_gt hspos
  suffices H : ∀ k (C : Finset α), C ⊆ F.biUnion id → (F.biUnion id).card - C.card = k →
      ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
        (s : ℝ) ^ ((C.card : ℤ) - (T.card : ℤ)) ≤ 1 by
    intro C hC
    exact H _ C hC rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro C hC hk
    by_cases hcase : ∀ L ∈ F, (L ∩ C).Nonempty
    · have hsub : (minimal_hitting_sets F).filter (fun T => C ⊆ T) ⊆ {C} := by
        intro T hT
        rw [mem_singleton]
        obtain ⟨hTm, hCT⟩ := mem_filter.1 hT
        have hC' : ∀ L ∈ F, (C ∩ L).Nonempty := by
          intro L hL
          obtain ⟨x, hx⟩ := hcase L hL
          rw [mem_inter] at hx
          exact ⟨x, mem_inter.mpr ⟨hx.2, hx.1⟩⟩
        obtain ⟨R, hRC, hRm⟩ := hitting_weight_adjoin_unconditional_ge_aux6 F C hC hC'
        have hRT : R = T := hitting_weight_adjoin_unconditional_ge_aux5 hTm (hRC.trans hCT)
          (hitting_weight_adjoin_unconditional_ge_aux2 hRm)
        exact subset_antisymm (hRT ▸ hRC) hCT
      have h1 : ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
          (s : ℝ) ^ ((C.card : ℤ) - (T.card : ℤ)) ≤
          ∑ T ∈ ({C} : Finset (Finset α)), (s : ℝ) ^ ((C.card : ℤ) - (T.card : ℤ)) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro i hi _; exact zpow_nonneg (le_of_lt hspos) _
      simpa using h1
    · push Not at hcase
      obtain ⟨L, hLF, hLdisj⟩ := hcase
      have hLC : ∀ x ∈ L, x ∉ C := by
        intro x hxL hxC
        have hm : x ∈ L ∩ C := mem_inter.mpr ⟨hxL, hxC⟩
        rw [hLdisj] at hm
        exact absurd hm (by simp)
      have key : ∀ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
          (s:ℝ) ^ ((C.card:ℤ)-(T.card:ℤ)) ≤
          (1/(s:ℝ)) * ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)) := by
        intro T hT
        obtain ⟨hTm, hCT⟩ := mem_filter.1 hT
        obtain ⟨x0, hx0⟩ := hitting_weight_adjoin_unconditional_ge_aux2 hTm L hLF
        rw [mem_inter] at hx0
        have hcard : ∀ x ∈ L.filter (fun x => x ∈ T), (C ∪ {x}).card = C.card + 1 := by
          intro x hx
          rw [mem_filter] at hx
          rw [Finset.union_singleton, card_insert_of_notMem (hLC x hx.1)]
        have hsum1 : ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ))
            = ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C.card:ℤ)+1)-(T.card:ℤ)) :=
          sum_congr rfl (fun x hx => by rw [hcard x hx, Nat.cast_add, Nat.cast_one])
        have hsum2 : ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C.card:ℤ)+1)-(T.card:ℤ))
            = ((L.filter (fun x => x ∈ T)).card : ℝ) * (s:ℝ) ^ (((C.card:ℤ)+1)-(T.card:ℤ)) := by
          rw [sum_const, nsmul_eq_mul]
        have hk1 : (1:ℝ) ≤ ((L.filter (fun x => x ∈ T)).card : ℝ) := by
          have hpos : 0 < (L.filter (fun x => x ∈ T)).card := by
            rw [card_pos]; exact ⟨x0, mem_filter.mpr ⟨hx0.2, hx0.1⟩⟩
          exact_mod_cast hpos
        have hpow : (s:ℝ) ^ (((C.card:ℤ)+1)-(T.card:ℤ)) = (s:ℝ) * (s:ℝ)^((C.card:ℤ)-(T.card:ℤ)) := by
          have h1 : (((C.card:ℤ)+1)-(T.card:ℤ)) = ((C.card:ℤ)-(T.card:ℤ)) + 1 := by ring
          rw [h1, zpow_add₀ hsne, zpow_one, mul_comm]
        have hnn : 0 ≤ (s:ℝ)^((C.card:ℤ)-(T.card:ℤ)) := zpow_nonneg (le_of_lt hspos) _
        rw [hsum1, hsum2, hpow]
        have heq : (1/(s:ℝ)) * (((L.filter (fun x => x ∈ T)).card : ℝ) * ((s:ℝ) * (s:ℝ)^((C.card:ℤ)-(T.card:ℤ))))
            = ((L.filter (fun x => x ∈ T)).card : ℝ) * ((s:ℝ)^((C.card:ℤ)-(T.card:ℤ))) := by
          have h1 : (1/(s:ℝ)) * (s:ℝ) = 1 := by field_simp
          calc (1/(s:ℝ)) * (((L.filter (fun x => x ∈ T)).card : ℝ) * ((s:ℝ) * (s:ℝ)^((C.card:ℤ)-(T.card:ℤ))))
              = (((L.filter (fun x => x ∈ T)).card : ℝ) * ((s:ℝ)^((C.card:ℤ)-(T.card:ℤ)))) * ((1/(s:ℝ)) * (s:ℝ)) := by
                ring
            _ = ((L.filter (fun x => x ∈ T)).card : ℝ) * ((s:ℝ)^((C.card:ℤ)-(T.card:ℤ))) := by
                rw [h1, mul_one]
        rw [heq]
        nlinarith [hk1, hnn]
      have hswap : ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
            ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ))
          = ∑ x ∈ L, ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ∪ {x} ⊆ T),
            (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)) := by
        have e1 : ∀ T : Finset α, (∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)))
            = ∑ x ∈ L, (if x ∈ T then (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)) else 0) :=
          fun T => Finset.sum_filter _ _
        simp only [e1]
        rw [sum_comm]
        refine sum_congr rfl (fun x hx => ?_)
        have hfil : ((minimal_hitting_sets F).filter (fun T => C ⊆ T)).filter (fun T => x ∈ T)
            = (minimal_hitting_sets F).filter (fun T => C ∪ {x} ⊆ T) := by
          ext T
          simp only [mem_filter]
          constructor
          · rintro ⟨⟨hT, hCT⟩, hxT⟩
            rw [Finset.union_singleton]
            exact ⟨hT, insert_subset hxT hCT⟩
          · rintro ⟨hT, hsub⟩
            rw [Finset.union_singleton] at hsub
            exact ⟨⟨hT, fun y hy => hsub (mem_insert_of_mem hy)⟩, hsub (mem_insert_self x C)⟩
        rw [← Finset.sum_filter (s := (minimal_hitting_sets F).filter (fun T => C ⊆ T)) (p := fun T => x ∈ T)]
        rw [hfil]
      calc ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T), (s:ℝ) ^ ((C.card:ℤ)-(T.card:ℤ))
          ≤ ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
              (1/(s:ℝ)) * ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)) :=
            sum_le_sum key
        _ = (1/(s:ℝ)) * ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ⊆ T),
              ∑ x ∈ L.filter (fun x => x ∈ T), (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)) := by
            rw [Finset.mul_sum]
        _ = (1/(s:ℝ)) * ∑ x ∈ L, ∑ T ∈ (minimal_hitting_sets F).filter (fun T => C ∪ {x} ⊆ T),
              (s:ℝ) ^ (((C ∪ {x}).card:ℤ)-(T.card:ℤ)) := by
            rw [hswap]
        _ ≤ (1/(s:ℝ)) * ∑ x ∈ L, 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply sum_le_sum
            intro x hx
            have hxU : x ∈ F.biUnion id := mem_biUnion.2 ⟨L, hLF, hx⟩
            have hCx : C ∪ {x} ⊆ F.biUnion id := by
              rw [Finset.union_singleton]; exact insert_subset hxU hC
            have hcx : (C ∪ {x}).card = C.card + 1 := by
              rw [Finset.union_singleton, card_insert_of_notMem (hLC x hx)]
            have hle1 : (C ∪ {x}).card ≤ (F.biUnion id).card := card_le_card hCx
            have hCcard : C.card ≤ (F.biUnion id).card := card_le_card hC
            have hlt : (F.biUnion id).card - (C ∪ {x}).card < k := by omega
            exact ih _ hlt (C ∪ {x}) hCx rfl
        _ = 1 := by
            have h1 : ∑ x ∈ L, (1:ℝ) = (s:ℝ) := by
              rw [← hF L hLF]; simp
            rw [h1]
            field_simp

lemma hitting_weight_adjoin_unconditional_ge_aux9 {α : Type*} [DecidableEq α] (s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Finset α)) (hA : ∀ L ∈ A, L.card = s) (C : Finset α) (hC : C ⊆ A.biUnion id) :
    ∑ T ∈ (minimal_hitting_sets A).filter (fun T => C ⊆ T), (s:ℝ)^(-(T.card:ℤ))
      ≤ (s:ℝ)^(-(C.card:ℤ)) := by
  have hspos : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hsne : (s:ℝ) ≠ 0 := ne_of_gt hspos
  have hext := hitting_weight_adjoin_unconditional_ge_aux8 s hs A hA C hC
  have key : ∀ T ∈ (minimal_hitting_sets A).filter (fun T => C ⊆ T),
      (s:ℝ)^(-(T.card:ℤ)) = (s:ℝ)^(-(C.card:ℤ)) * (s:ℝ)^((C.card:ℤ)-(T.card:ℤ)) := by
    intro T hT
    rw [← zpow_add₀ hsne]
    congr 1
    ring
  calc ∑ T ∈ (minimal_hitting_sets A).filter (fun T => C ⊆ T), (s:ℝ)^(-(T.card:ℤ))
      = ∑ T ∈ (minimal_hitting_sets A).filter (fun T => C ⊆ T),
          (s:ℝ)^(-(C.card:ℤ)) * (s:ℝ)^((C.card:ℤ)-(T.card:ℤ)) := sum_congr rfl key
    _ = (s:ℝ)^(-(C.card:ℤ)) * ∑ T ∈ (minimal_hitting_sets A).filter (fun T => C ⊆ T),
          (s:ℝ)^((C.card:ℤ)-(T.card:ℤ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (s:ℝ)^(-(C.card:ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hext (zpow_nonneg (le_of_lt hspos) _)
    _ = (s:ℝ)^(-(C.card:ℤ)) := mul_one _

lemma hitting_weight_adjoin_unconditional_ge_aux10 {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {D T : Finset α} (hT : T ∈ minimal_hitting_sets A)
    (hTD : (T ∩ D).Nonempty) : T ∈ minimal_hitting_sets (insert D A) := by
  rw [hitting_weight_adjoin_unconditional_ge_aux1] at hT ⊢
  obtain ⟨h1, h2, h3⟩ := hT
  exact ⟨fun x hx => let ⟨L, hL, hxL⟩ := mem_biUnion.1 (h1 hx); mem_biUnion.2 ⟨L, mem_insert_of_mem hL, hxL⟩,
    fun L hL => (mem_insert.1 hL).elim (fun h => h ▸ hTD) (fun h => h2 L h),
    fun S hS hShit => h3 S hS (fun L hL => hShit L (mem_insert_of_mem hL))⟩

lemma hitting_weight_adjoin_unconditional_ge_aux11 {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {D U : Finset α} (hU : U ∈ minimal_hitting_sets (insert D A)) :
    (U ∩ D).Nonempty :=
  hitting_weight_adjoin_unconditional_ge_aux2 hU D (mem_insert_self D A)

lemma hitting_weight_adjoin_unconditional_ge_aux12 {α : Type*} [DecidableEq α]
    (A : Finset (Finset α)) (D : Finset α) :
    minimal_hitting_sets (insert D A) ∩ minimal_hitting_sets A
      = (minimal_hitting_sets A).filter (fun T => (T ∩ D).Nonempty) := by
  ext T
  simp only [mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.2, hitting_weight_adjoin_unconditional_ge_aux11 h.1⟩,
    fun h => ⟨hitting_weight_adjoin_unconditional_ge_aux10 h.1 h.2, h.1⟩⟩

lemma hitting_weight_adjoin_unconditional_ge_aux13 {α : Type*} [DecidableEq α] (s : ℕ) (hs : 1 ≤ s)
    {Q : Finset α} {c : α} (hc : c ∉ Q) :
    (s:ℝ)^(-(((Q ∪ {c}).card):ℤ)) = (s:ℝ)^(-(Q.card:ℤ)) * (s:ℝ)⁻¹ := by
  have hspos : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hsne : (s:ℝ) ≠ 0 := ne_of_gt hspos
  rw [Finset.union_singleton, card_insert_of_notMem hc, Nat.cast_add, Nat.cast_one]
  have h1 : -((Q.card:ℤ) + 1) = (-(Q.card:ℤ)) + (-1) := by ring
  rw [h1, zpow_add₀ hsne, zpow_neg_one]

lemma hitting_weight_adjoin_unconditional_ge_aux14 {α : Type*} [DecidableEq α] (s : ℕ) (hs : 1 ≤ s)
    {T : Finset α} {c : α} (hc : c ∈ T) :
    (s:ℝ)^(-(((T \ {c}).card):ℤ)) = (s:ℝ) * (s:ℝ)^(-(T.card:ℤ)) := by
  have hspos : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hsne : (s:ℝ) ≠ 0 := ne_of_gt hspos
  have hcard : (T \ {c}).card = T.card - 1 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hc, Finset.card_singleton]
  have hTpos : 1 ≤ T.card := Finset.card_pos.2 ⟨c, hc⟩
  rw [hcard, Nat.cast_sub hTpos, Nat.cast_one]
  have h1 : -((T.card:ℤ) - 1) = (-(T.card:ℤ)) + 1 := by ring
  rw [h1, zpow_add₀ hsne, zpow_one, mul_comm]

lemma hitting_weight_adjoin_unconditional_ge_aux15 {α : Type*} [DecidableEq α] {Q D : Finset α} {c : α}
    (hQd : Q ∩ D = ∅) (hc : c ∈ D) : (Q ∪ {c}) ∩ D = {c} := by
  rw [Finset.union_inter_distrib_right, hQd, Finset.empty_union]
  exact Finset.singleton_inter_of_mem hc

lemma hitting_weight_adjoin_unconditional_ge_aux16 {α : Type*} [DecidableEq α] {Q Q' : Finset α}
    {D : Finset α} {c c' : α} (hQd : Q ∩ D = ∅) (hc : c ∈ D) (hQd' : Q' ∩ D = ∅) (hc' : c' ∈ D)
    (heq : Q ∪ {c} = Q' ∪ {c'}) : Q = Q' ∧ c = c' := by
  have h1 : (Q ∪ {c}) ∩ D = {c} := hitting_weight_adjoin_unconditional_ge_aux15 hQd hc
  have h2 : (Q' ∪ {c'}) ∩ D = {c'} := hitting_weight_adjoin_unconditional_ge_aux15 hQd' hc'
  have hcc : c = c' := by
    rw [heq, h2] at h1
    exact (Finset.singleton_inj.1 h1).symm
  subst hcc
  have hcQ : c ∉ Q := by
    intro h
    have hm : c ∈ Q ∩ D := mem_inter.mpr ⟨h, hc⟩
    rw [hQd] at hm
    exact absurd hm (by simp)
  have hcQ' : c ∉ Q' := by
    intro h
    have hm : c ∈ Q' ∩ D := mem_inter.mpr ⟨h, hc'⟩
    rw [hQd'] at hm
    exact absurd hm (by simp)
  refine ⟨?_, rfl⟩
  ext y
  constructor
  · intro hy
    have h3 : y ∈ Q' ∪ {c} := by rw [← heq]; exact mem_union_left {c} hy
    rcases mem_union.1 h3 with h | h
    · exact h
    · rw [mem_singleton] at h; subst h; exact absurd hy hcQ
  · intro hy
    have h3 : y ∈ Q ∪ {c} := by rw [heq]; exact mem_union_left {c} hy
    rcases mem_union.1 h3 with h | h
    · exact h
    · rw [mem_singleton] at h; subst h; exact absurd hy hcQ'

lemma hitting_weight_adjoin_unconditional_ge_aux17 {α : Type*} [DecidableEq α] (s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Finset α)) (D : Finset α) :
    ∑ e ∈ (minimal_hitting_sets A).filter (fun Q => ¬ (Q ∩ D).Nonempty) ×ˢ D,
        (s:ℝ)^(-(((e.1 ∪ {e.2}).card):ℤ))
      = (D.card : ℝ) * ((s:ℝ)⁻¹ * ∑ Q ∈ (minimal_hitting_sets A).filter (fun Q => ¬ (Q ∩ D).Nonempty), (s:ℝ)^(-(Q.card:ℤ))) := by
  rw [Finset.sum_product]
  have hinner : ∀ Q ∈ (minimal_hitting_sets A).filter (fun Q => ¬ (Q ∩ D).Nonempty),
      ∑ c ∈ D, (s:ℝ)^(-(((Q ∪ {c}).card):ℤ)) = (D.card : ℝ) * ((s:ℝ)^(-(Q.card:ℤ)) * (s:ℝ)⁻¹) := by
    intro Q hQ
    have hQd : Q ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
    have hconst : ∀ c ∈ D, (s:ℝ)^(-(((Q ∪ {c}).card):ℤ)) = (s:ℝ)^(-(Q.card:ℤ)) * (s:ℝ)⁻¹ := by
      intro c hc
      have hcQ : c ∉ Q := by
        intro h
        have hm : c ∈ Q ∩ D := mem_inter.mpr ⟨h, hc⟩
        rw [hQd] at hm
        exact absurd hm (by simp)
      exact hitting_weight_adjoin_unconditional_ge_aux13 s hs hcQ
    rw [Finset.sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  ring

lemma hitting_weight_adjoin_unconditional_ge_aux18 (s d H S V L : ℝ) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (h1 : V ≥ H + (d/s)*S - L) (h2 : L ≤ (d/s)*S) (h3 : L ≤ ((s-1)/s)*H) :
    (s + d - 1) * V ≥ d * (H + S) := by
  have hs0 : (0:ℝ) < s := by linarith
  have hden : 0 < s + d - 1 := by linarith
  have hV1 : H ≤ V := by linarith [h1, h2]
  have hV2 : V ≥ (1/s)*H + (d/s)*S := by
    have h3' : H + (d/s)*S - ((s-1)/s)*H = (1/s)*H + (d/s)*S := by
      field_simp
      ring
    linarith [h1, h3, h3']
  rcases lt_or_ge (d*S) ((s-1)*H) with hcase | hcase
  · nlinarith [hV1, hcase, hden]
  · have hnum : 0 ≤ (d-1) * (d*S - (s-1)*H) := by
      have hd1 : 0 ≤ d - 1 := by linarith
      exact mul_nonneg hd1 (by linarith)
    have hkey : 0 ≤ (s + d - 1) * ((1/s)*H + (d/s)*S) - d*(H+S) := by
      have heq : s * ((s + d - 1) * ((1/s)*H + (d/s)*S) - d*(H+S)) = (d-1) * (d*S - (s-1)*H) := by
        field_simp
        ring
      nlinarith [heq, hnum, hs0]
    nlinarith [hV2, hkey, hden]

/-- Unconditional lower bound on hitting weight under adjoining one list (Lemma 7.9). -/
theorem hitting_weight_adjoin_unconditional_ge {α : Type*} [DecidableEq α]
    (s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Finset α)) (hA : ∀ S ∈ A, S.card = s)
    (D : Finset α) (hDpos : 0 < D.card) (hD : D.card ≤ s) :
    let t : ℝ := (D.card : ℝ) / (s : ℝ)
    hitting_weight s (insert D A) ≥
      (t / (1 + t - 1 / (s : ℝ))) * hitting_weight s A := by
  classical
  have hspos : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hs1 : (1:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hd1 : (1:ℝ) ≤ (D.card:ℝ) := by exact_mod_cast hDpos
  let w : Finset α → ℝ := fun T => (s:ℝ)^(-(T.card:ℤ))
  let M : Finset (Finset α) := minimal_hitting_sets A
  let MHs : Finset (Finset α) := minimal_hitting_sets (insert D A)
  let H : ℝ := ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), w T
  let S : ℝ := ∑ T ∈ M.filter (fun T => ¬(T ∩ D).Nonempty), w T
  let Ext : Finset (Finset α × α) := M.filter (fun Q => ¬(Q ∩ D).Nonempty) ×ˢ D
  let E : Finset α × α → Finset α := fun e => e.1 ∪ {e.2}
  let ExtMin : Finset (Finset α × α) := Ext.filter (fun e => E e ∈ MHs)
  have hW : hitting_weight s A = H + S := by
    show (∑ T ∈ M, w T) = H + S
    exact (Finset.sum_filter_add_sum_filter_not M (fun T => (T ∩ D).Nonempty) w).symm
  have hV : hitting_weight s (insert D A) = H + ∑ U ∈ MHs \ M, w U := by
    show (∑ U ∈ MHs, w U) = H + ∑ U ∈ MHs \ M, w U
    have hinter : M ∩ MHs = M.filter (fun T => (T ∩ D).Nonempty) := by
      rw [Finset.inter_comm]; exact hitting_weight_adjoin_unconditional_ge_aux12 A D
    have hsplit := Finset.sum_sdiff (s₁ := M ∩ MHs) (s₂ := MHs) (f := w) inter_subset_right
    have hdiff : MHs \ (M ∩ MHs) = MHs \ M := by
      ext U; simp only [mem_sdiff, mem_inter]; tauto
    rw [hdiff, hinter] at hsplit
    linarith [hsplit]
  have hExtN : ∑ e ∈ ExtMin, w (E e) ≤ ∑ U ∈ MHs \ M, w U := by
    have hinj : ∀ e ∈ ExtMin, ∀ e' ∈ ExtMin, E e = E e' → e = e' := by
      intro e he e' he' heq
      obtain ⟨heExt, -⟩ := mem_filter.1 he
      obtain ⟨heExt', -⟩ := mem_filter.1 he'
      obtain ⟨hQ, hc⟩ := mem_product.1 heExt
      obtain ⟨hQ', hc'⟩ := mem_product.1 heExt'
      have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
      have hQd' : e'.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ').2
      obtain ⟨h1, h2⟩ := hitting_weight_adjoin_unconditional_ge_aux16 hQd hc hQd' hc' heq
      obtain ⟨a, b⟩ := e
      obtain ⟨a', b'⟩ := e'
      simp only at h1 h2
      rw [h1, h2]
    have himage : ExtMin.image E ⊆ MHs \ M := by
      intro U hU
      obtain ⟨e, he, rfl⟩ := mem_image.1 hU
      obtain ⟨heExt, heMems⟩ := mem_filter.1 he
      refine mem_sdiff.mpr ⟨heMems, ?_⟩
      intro hEM
      obtain ⟨hQ, hc⟩ := mem_product.1 heExt
      have hQM : e.1 ∈ M := (mem_filter.1 hQ).1
      have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
      have hcQ : e.2 ∉ e.1 := by
        intro h
        have hm : e.2 ∈ e.1 ∩ D := mem_inter.mpr ⟨h, hc⟩
        rw [hQd] at hm
        exact absurd hm (by simp)
      have hne : e.1 ≠ E e := by
        intro h
        exact hcQ (h ▸ mem_union_right e.1 (mem_singleton_self e.2))
      exact hne (hitting_weight_adjoin_unconditional_ge_aux5 hEM subset_union_left
        (hitting_weight_adjoin_unconditional_ge_aux2 hQM))
    calc ∑ e ∈ ExtMin, w (E e) = ∑ U ∈ ExtMin.image E, w U := (Finset.sum_image hinj).symm
      _ ≤ ∑ U ∈ MHs \ M, w U :=
          Finset.sum_le_sum_of_subset_of_nonneg himage (fun i _ _ => zpow_nonneg (le_of_lt hspos) _)
  have hExtSum : ∑ e ∈ Ext, w (E e) = (D.card:ℝ) * (s:ℝ)⁻¹ * S := by
    have h := hitting_weight_adjoin_unconditional_ge_aux17 (s := s) hs A D
    calc ∑ e ∈ Ext, w (E e) = (D.card : ℝ) * ((s:ℝ)⁻¹ * S) := h
      _ = (D.card:ℝ) * (s:ℝ)⁻¹ * S := by ring
  have hLsdiff : ∑ e ∈ Ext \ ExtMin, w (E e) + ∑ e ∈ ExtMin, w (E e) = ∑ e ∈ Ext, w (E e) :=
    Finset.sum_sdiff (s₁ := ExtMin) (s₂ := Ext) (f := fun e => w (E e)) (filter_subset _ _)
  have hLH : ∑ e ∈ Ext \ ExtMin, w (E e) ≤ (((s:ℝ)-1)/(s:ℝ)) * H := by
    have hperT : ∀ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
        ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e) ≤ (((s:ℝ)-1)/(s:ℝ)) * w T := by
      intro T hT
      have hTM : T ∈ M := (mem_filter.1 hT).1
      have hTne : (T ∩ D).Nonempty := (mem_filter.1 hT).2
      by_cases hsing : ∃ c, T ∩ D = {c}
      · obtain ⟨c0, hc0⟩ := hsing
        have hc0mem : c0 ∈ T ∩ D := by rw [hc0]; exact mem_singleton_self c0
        have hc0T : c0 ∈ T := mem_of_mem_inter_left hc0mem
        have hstep : ∀ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), e.2 = c0 ∧ T \ {c0} ⊆ e.1 := by
          intro e he
          obtain ⟨hes1, hTE⟩ := mem_filter.1 he
          obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
          obtain ⟨hQ, hc⟩ := mem_product.1 heExt
          have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
          have hED : (E e) ∩ D = {e.2} := hitting_weight_adjoin_unconditional_ge_aux15 hQd hc
          have hsubT : T ∩ D ⊆ {e.2} := by
            rw [← hED]
            intro y hy
            exact mem_inter.mpr ⟨hTE (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
          have hc2 : e.2 = c0 := by
            have h1 : c0 ∈ {e.2} := hsubT hc0mem
            rw [mem_singleton] at h1
            exact h1.symm
          refine ⟨hc2, ?_⟩
          intro y hy
          rw [mem_sdiff, mem_singleton] at hy
          have hyE : y ∈ e.1 ∪ {e.2} := hTE hy.1
          rcases mem_union.1 hyE with h | h
          · exact h
          · rw [mem_singleton] at h
            exact absurd (h.trans hc2) hy.2
        have hinj : ∀ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e),
            ∀ e' ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), e.1 = e'.1 → e = e' := by
          intro e he e' he' hEq
          obtain ⟨h1, -⟩ := hstep e he
          obtain ⟨h2, -⟩ := hstep e' he'
          obtain ⟨a, b⟩ := e
          obtain ⟨a', b'⟩ := e'
          simp only at h1 h2 hEq
          rw [h1, h2, hEq]
        have hwE : ∀ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e) = w (e.1) * (s:ℝ)⁻¹ := by
          intro e he
          obtain ⟨hes1, -⟩ := mem_filter.1 he
          obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
          obtain ⟨hQ, hc⟩ := mem_product.1 heExt
          have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
          have hcQ : e.2 ∉ e.1 := by
            intro h
            have hm : e.2 ∈ e.1 ∩ D := mem_inter.mpr ⟨h, hc⟩
            rw [hQd] at hm
            exact absurd hm (by simp)
          exact hitting_weight_adjoin_unconditional_ge_aux13 s hs hcQ
        have hbig : ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1) ≤ ((s:ℝ)-1) * w T := by
          have himg : ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1)
              = ∑ Q ∈ ((Ext \ ExtMin).filter (fun e => T ⊆ E e)).image (fun e => e.1), w Q :=
            (Finset.sum_image hinj).symm
          have hsub : ((Ext \ ExtMin).filter (fun e => T ⊆ E e)).image (fun e => e.1)
              ⊆ M.filter (fun Q => ¬(Q ∩ D).Nonempty ∧ T \ {c0} ⊆ Q) := by
            intro Q hQ
            obtain ⟨e, he, rfl⟩ := mem_image.1 hQ
            obtain ⟨hes1, hTE⟩ := mem_filter.1 he
            obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
            obtain ⟨hQm, -⟩ := mem_product.1 heExt
            exact mem_filter.mpr ⟨(mem_filter.1 hQm).1, (mem_filter.1 hQm).2, (hstep e he).2⟩
          have herase : M.filter (fun Q => ¬(Q ∩ D).Nonempty ∧ T \ {c0} ⊆ Q)
              ⊆ (M.filter (fun Q => T \ {c0} ⊆ Q)).erase T := by
            intro Q hQ
            obtain ⟨hQM, hQne, hQsub⟩ := mem_filter.1 hQ
            refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hQM, hQsub⟩⟩
            intro hQT
            rw [hQT] at hQne
            exact hQne hTne
          have hsum1 : ∑ Q ∈ M.filter (fun Q => ¬(Q ∩ D).Nonempty ∧ T \ {c0} ⊆ Q), w Q
              ≤ ∑ Q ∈ (M.filter (fun Q => T \ {c0} ⊆ Q)).erase T, w Q :=
            Finset.sum_le_sum_of_subset_of_nonneg herase (fun i _ _ => zpow_nonneg (le_of_lt hspos) _)
          have hTmem : T ∈ M.filter (fun Q => T \ {c0} ⊆ Q) := mem_filter.mpr ⟨hTM, sdiff_subset⟩
          have hsum3 : ∑ Q ∈ M.filter (fun Q => T \ {c0} ⊆ Q), w Q ≤ (s:ℝ) * w T := by
            have hC : T \ {c0} ⊆ A.biUnion id :=
              subset_trans sdiff_subset (hitting_weight_adjoin_unconditional_ge_aux3 hTM)
            have h9 := hitting_weight_adjoin_unconditional_ge_aux9 s hs A hA (T \ {c0}) hC
            have hwv : (s:ℝ)^(-(((T \ {c0}).card):ℤ)) = (s:ℝ) * w T :=
              hitting_weight_adjoin_unconditional_ge_aux14 s hs hc0T
            calc ∑ Q ∈ M.filter (fun Q => T \ {c0} ⊆ Q), w Q
                = ∑ Q ∈ (minimal_hitting_sets A).filter (fun Q => T \ {c0} ⊆ Q), w Q := rfl
              _ ≤ (s:ℝ)^(-(((T \ {c0}).card):ℤ)) := h9
              _ = (s:ℝ) * w T := hwv
          have heraseSum : ∑ Q ∈ (M.filter (fun Q => T \ {c0} ⊆ Q)).erase T, w Q
              = ∑ Q ∈ M.filter (fun Q => T \ {c0} ⊆ Q), w Q - w T := by
            have h := Finset.sum_erase_add (M.filter (fun Q => T \ {c0} ⊆ Q)) w hTmem
            linarith [h]
          calc ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1)
              = ∑ Q ∈ ((Ext \ ExtMin).filter (fun e => T ⊆ E e)).image (fun e => e.1), w Q := himg
            _ ≤ ∑ Q ∈ M.filter (fun Q => ¬(Q ∩ D).Nonempty ∧ T \ {c0} ⊆ Q), w Q :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => zpow_nonneg (le_of_lt hspos) _)
            _ ≤ ∑ Q ∈ (M.filter (fun Q => T \ {c0} ⊆ Q)).erase T, w Q := hsum1
            _ = ∑ Q ∈ M.filter (fun Q => T \ {c0} ⊆ Q), w Q - w T := heraseSum
            _ ≤ (s:ℝ) * w T - w T := by linarith [hsum3]
            _ = ((s:ℝ)-1) * w T := by ring
        calc ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e)
            = ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1) * (s:ℝ)⁻¹ := sum_congr rfl hwE
          _ = (∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (e.1)) * (s:ℝ)⁻¹ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (((s:ℝ)-1) * w T) * (s:ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hbig (by positivity)
          _ = (((s:ℝ)-1)/(s:ℝ)) * w T := by ring
      · have hempty : (Ext \ ExtMin).filter (fun e => T ⊆ E e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.2
          intro e he
          obtain ⟨hes1, hTE⟩ := mem_filter.1 he
          obtain ⟨heExt, -⟩ := mem_sdiff.1 hes1
          obtain ⟨hQ, hc⟩ := mem_product.1 heExt
          have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
          have hED : (E e) ∩ D = {e.2} := hitting_weight_adjoin_unconditional_ge_aux15 hQd hc
          apply hsing
          refine ⟨e.2, ?_⟩
          apply Finset.Subset.antisymm
          · intro y hy
            have h1 : y ∈ (E e) ∩ D := mem_inter.mpr ⟨hTE (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
            rwa [hED] at h1
          · intro y hy
            rw [mem_singleton] at hy
            obtain ⟨y0, hy0⟩ := hTne
            have hy0' := mem_inter.mp hy0
            have h1 : y0 ∈ (E e) ∩ D := mem_inter.mpr ⟨hTE hy0'.1, hy0'.2⟩
            rw [hED, mem_singleton] at h1
            rw [hy, ← h1]
            exact mem_inter.mpr ⟨hy0'.1, hy0'.2⟩
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hspos)) (zpow_nonneg (le_of_lt hspos) _)
    have hex : ∀ e ∈ Ext \ ExtMin, ∃ T ∈ M.filter (fun T => (T ∩ D).Nonempty), T ⊆ E e := by
      intro e he
      obtain ⟨heExt, heNotMin⟩ := mem_sdiff.1 he
      obtain ⟨hQ, hc⟩ := mem_product.1 heExt
      have hQM : e.1 ∈ M := (mem_filter.1 hQ).1
      have hQd : e.1 ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2
      have hEhit : ∀ L ∈ insert D A, ((E e) ∩ L).Nonempty := by
        intro L hL
        rcases mem_insert.1 hL with rfl | hL
        · exact ⟨e.2, mem_inter.mpr ⟨mem_union_right e.1 (mem_singleton_self e.2), hc⟩⟩
        · obtain ⟨x, hx⟩ := hitting_weight_adjoin_unconditional_ge_aux2 hQM L hL
          rw [mem_inter] at hx
          exact ⟨x, mem_inter.mpr ⟨mem_union_left {e.2} hx.1, hx.2⟩⟩
      obtain ⟨U, hUE, hUmin⟩ := hitting_weight_adjoin_unconditional_ge_aux7 (insert D A) hEhit
      have hUne : U ≠ E e := fun h => heNotMin (mem_filter.mpr ⟨heExt, h ▸ hUmin⟩)
      have hUhitA : ∀ L ∈ A, (U ∩ L).Nonempty :=
        fun L hL => hitting_weight_adjoin_unconditional_ge_aux2 hUmin L (mem_insert_of_mem hL)
      obtain ⟨T, hTU, hTM⟩ := hitting_weight_adjoin_unconditional_ge_aux7 A hUhitA
      have hTUe : T ⊆ E e := fun y hy => hUE (hTU hy)
      refine ⟨T, mem_filter.mpr ⟨hTM, ?_⟩, hTUe⟩
      by_contra hcon
      have hTsub : T ⊆ e.1 := by
        intro y hy
        have hyE : y ∈ e.1 ∪ {e.2} := hTUe hy
        rcases mem_union.1 hyE with h | h
        · exact h
        · rw [mem_singleton] at h
          subst h
          exact absurd ⟨e.2, mem_inter.mpr ⟨hy, hc⟩⟩ hcon
      have hTeq : T = e.1 :=
        hitting_weight_adjoin_unconditional_ge_aux5 hQM hTsub (hitting_weight_adjoin_unconditional_ge_aux2 hTM)
      have hqU : e.1 ⊆ U := fun y hy => hTU (hTeq ▸ hy)
      have hUD : (U ∩ D).Nonempty :=
        hitting_weight_adjoin_unconditional_ge_aux2 hUmin D (mem_insert_self D A)
      obtain ⟨z, hz⟩ := hUD
      have hz' := mem_inter.mp hz
      have hzE : z ∈ e.1 ∪ {e.2} := hUE hz'.1
      have hzc : z = e.2 := by
        rcases mem_union.1 hzE with h | h
        · have hzQ : z ∈ e.1 ∩ D := mem_inter.mpr ⟨h, hz'.2⟩
          rw [hQd] at hzQ
          exact absurd hzQ (by simp)
        · rw [mem_singleton] at h; exact h
      have hEU : E e ⊆ U := by
        intro y hy
        rcases mem_union.1 hy with h | h
        · exact hqU h
        · rw [mem_singleton] at h
          rw [h, ← hzc]
          exact hz'.1
      exact hUne (Subset.antisymm hUE hEU)
    have hsingle : ∀ e ∈ Ext \ ExtMin, w (E e) ≤
        ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), (if T ⊆ E e then w (E e) else 0) := by
      intro e he
      obtain ⟨T0, hT0, hT0sub⟩ := hex e he
      have hnonneg : ∀ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
          0 ≤ (if T ⊆ E e then w (E e) else 0) := by
        intro T _
        by_cases h : T ⊆ E e
        · simp only [h, if_true]; exact zpow_nonneg (le_of_lt hspos) _
        · simp only [h, if_false]; exact le_refl 0
      have hle := Finset.single_le_sum hnonneg hT0
      simpa [hT0sub] using hle
    calc ∑ e ∈ Ext \ ExtMin, w (E e)
        ≤ ∑ e ∈ Ext \ ExtMin,
            ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), (if T ⊆ E e then w (E e) else 0) :=
          Finset.sum_le_sum hsingle
      _ = ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
            ∑ e ∈ Ext \ ExtMin, (if T ⊆ E e then w (E e) else 0) := Finset.sum_comm
      _ = ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty),
            ∑ e ∈ (Ext \ ExtMin).filter (fun e => T ⊆ E e), w (E e) := by
          apply Finset.sum_congr rfl
          intro T _
          exact (Finset.sum_filter _ _).symm
      _ ≤ ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), (((s:ℝ)-1)/(s:ℝ)) * w T :=
          Finset.sum_le_sum hperT
      _ = (((s:ℝ)-1)/(s:ℝ)) * H := by
          rw [show H = ∑ T ∈ M.filter (fun T => (T ∩ D).Nonempty), w T from rfl, Finset.mul_sum]
  have h1 : hitting_weight s (insert D A) ≥ H + ((D.card:ℝ)/(s:ℝ))*S - ∑ e ∈ Ext \ ExtMin, w (E e) := by
    have hEl : ∑ e ∈ ExtMin, w (E e) = (D.card:ℝ)*(s:ℝ)⁻¹*S - ∑ e ∈ Ext \ ExtMin, w (E e) := by
      linarith [hLsdiff, hExtSum]
    have hds : (D.card:ℝ)/(s:ℝ) = (D.card:ℝ)*(s:ℝ)⁻¹ := div_eq_mul_inv (D.card:ℝ) (s:ℝ)
    rw [hds]
    linarith [hV, hExtN, hEl]
  have h2 : ∑ e ∈ Ext \ ExtMin, w (E e) ≤ ((D.card:ℝ)/(s:ℝ))*S := by
    have hnn : 0 ≤ ∑ e ∈ ExtMin, w (E e) :=
      Finset.sum_nonneg (fun e _ => zpow_nonneg (le_of_lt hspos) _)
    have hds : (D.card:ℝ)/(s:ℝ) = (D.card:ℝ)*(s:ℝ)⁻¹ := div_eq_mul_inv (D.card:ℝ) (s:ℝ)
    rw [hds]
    linarith [hLsdiff, hExtSum, hnn]
  have key := hitting_weight_adjoin_unconditional_ge_aux18 (s:ℝ) (D.card:ℝ) H S
    (hitting_weight s (insert D A)) (∑ e ∈ Ext \ ExtMin, w (E e)) (by exact_mod_cast hs) hd1 h1 h2 hLH
  have hfac : ((D.card:ℝ)/(s:ℝ)) / (1 + (D.card:ℝ)/(s:ℝ) - 1/(s:ℝ))
      = (D.card:ℝ)/((s:ℝ) + (D.card:ℝ) - 1) := by
    have hsne : (s:ℝ) ≠ 0 := ne_of_gt hspos
    have hden' : (s:ℝ) + (D.card:ℝ) - 1 ≠ 0 := by
      have hh : (0:ℝ) < (s:ℝ) + (D.card:ℝ) - 1 := by linarith
      linarith
    field_simp
  dsimp only
  rw [hfac, hW]
  have hden : (0:ℝ) < (s:ℝ) + (D.card:ℝ) - 1 := by linarith
  rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith [key]
