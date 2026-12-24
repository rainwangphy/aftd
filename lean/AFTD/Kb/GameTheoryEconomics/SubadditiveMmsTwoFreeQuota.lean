import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTwoFreeQuotaSelection
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# subadditive_mms_two_free_quota

Topic: fair_division   Node: 4c116deff548

Provenance: helper lemma. OP-4106, session 6 on subadditive_half_mms, state/campaigns/subadditive_half_mms/two_free.md. Compare arXiv:2612.31277 §4 and the three-agent mixed benchmarks in arXiv:2502.05141 §4.1.

Let k and m be natural numbers. For k+2 agents on m goods, all valuations are normalized, monotone and subadditive. The first two agents have strictly positive (k+2)-way maximin shares. Each of the remaining k agents has k+1 disjoint candidate classes. Each class has a positive integral quota r and at least 2r−1 goods, and every r goods of the class are worth at least half that agent's (k+2)-way maximin share. A complete allocation meeting half of the (k+2)-way maximin share of every agent exists.
-/

open Classical

noncomputable def subadditive_mms_two_free_quota_sigma {k m : ℕ}
    (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m)) :
    Fin m → Fin (k+2) := fun x =>
  if x ∈ S then 0
  else if x ∈ T then Fin.succ 0
  else if h : ∃ i : Fin k, x ∈ A i then (Classical.choose h).succ.succ
  else 0

lemma subadditive_mms_two_free_quota_sigma_S {k m : ℕ} (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m))
    (x : Fin m) (hx : x ∈ S) : subadditive_mms_two_free_quota_sigma S T A x = 0 := by
  dsimp [subadditive_mms_two_free_quota_sigma]
  rw [if_pos hx]

lemma subadditive_mms_two_free_quota_sigma_T {k m : ℕ} (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m))
    (hST : Disjoint S T) (x : Fin m) (hx : x ∈ T) :
    subadditive_mms_two_free_quota_sigma S T A x = Fin.succ 0 := by
  dsimp [subadditive_mms_two_free_quota_sigma]
  have : x ∉ S := fun hS => Finset.disjoint_left.mp hST hS hx
  rw [if_neg this, if_pos hx]

lemma subadditive_mms_two_free_quota_sigma_A {k m : ℕ} (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m))
    (hSA : ∀ i, Disjoint (A i) S) (hTA : ∀ i, Disjoint (A i) T)
    (hAA : Pairwise fun i l => Disjoint (A i) (A l))
    (i : Fin k) (x : Fin m) (hx : x ∈ A i) :
    subadditive_mms_two_free_quota_sigma S T A x = i.succ.succ := by
  dsimp [subadditive_mms_two_free_quota_sigma]
  have hS : x ∉ S := fun h => Finset.disjoint_right.mp (hSA i) h hx
  have hT : x ∉ T := fun h => Finset.disjoint_right.mp (hTA i) h hx
  rw [if_neg hS, if_neg hT]
  have hex : ∃ j : Fin k, x ∈ A j := ⟨i, hx⟩
  rw [dif_pos hex]
  have hj : x ∈ A (Classical.choose hex) := Classical.choose_spec hex
  have heq : Classical.choose hex = i := by
    by_contra hneq
    exact Finset.disjoint_left.mp (hAA hneq) hj hx
  rw [heq]

lemma subadditive_mms_two_free_quota_subset_zero {k m : ℕ} (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m)) :
    S ⊆ bundle_of (subadditive_mms_two_free_quota_sigma S T A) 0 := by
  intro x hx
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
  exact subadditive_mms_two_free_quota_sigma_S S T A x hx

lemma subadditive_mms_two_free_quota_subset_one {k m : ℕ} (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m))
    (hST : Disjoint S T) :
    T ⊆ bundle_of (subadditive_mms_two_free_quota_sigma S T A) (Fin.succ 0) := by
  intro x hx
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
  exact subadditive_mms_two_free_quota_sigma_T S T A hST x hx

lemma subadditive_mms_two_free_quota_subset_succ_succ {k m : ℕ} (S T : Finset (Fin m)) (A : Fin k → Finset (Fin m))
    (hSA : ∀ i, Disjoint (A i) S) (hTA : ∀ i, Disjoint (A i) T)
    (hAA : Pairwise fun i l => Disjoint (A i) (A l)) (i : Fin k) :
    A i ⊆ bundle_of (subadditive_mms_two_free_quota_sigma S T A) i.succ.succ := by
  intro x hx
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
  exact subadditive_mms_two_free_quota_sigma_A S T A hSA hTA hAA i x hx

lemma subadditive_mms_two_free_quota_exists_partition {m n : ℕ} (hn : 0 < n) {v : Finset (Fin m) → ℝ}
    (h0 : v ∅ = 0) (hv : is_monotone_valuation v)
    (hpos : 0 < maximin_share v n) :
    ∃ P : Fin m → Fin n, ∀ j, maximin_share v n ≤ v (bundle_of P j) := by
  have h := mms_partition_or_zero hn h0 hv
  by_cases hP : ∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty
  · rcases h.1 hP with ⟨P, hP_mms⟩
    exact ⟨P, fun j => (hP_mms j).2⟩
  · have hle0 := h.2 hP
    linarith

lemma subadditive_mms_two_free_quota_pairwise_disjoint {m n : ℕ} (P : Fin m → Fin n) :
    Pairwise fun j l => Disjoint (bundle_of P j) (bundle_of P l) := by
  intro j l hjl
  rw [Finset.disjoint_left]
  intro x hx
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro hx'
  apply hjl
  rw [← hx, ← hx']

lemma subadditive_mms_two_free_quota_split_half {m : ℕ} (v : Finset (Fin m) → ℝ)
    (h_sub : ∀ S T, v (S ∪ T) ≤ v S + v T)
    (X T : Finset (Fin m)) (hT : T ⊆ X) (M : ℝ) (hM : M ≤ v X) :
    (1/2 : ℝ) * M ≤ v T ∨ (1/2 : ℝ) * M ≤ v (X \ T) := by
  have hunion : T ∪ (X \ T) = X := Finset.union_sdiff_of_subset hT
  have h_le : v X ≤ v T + v (X \ T) := by
    nth_rw 1 [← hunion]
    exact h_sub T (X \ T)
  by_contra! h
  have : v T + v (X \ T) < M := by linarith
  linarith

theorem subadditive_mms_two_free_quota (k m : ℕ) (v : Fin (k+2) → Finset (Fin m) → ℝ)
    (B : Fin k → Fin (k+1) → Finset (Fin m)) (q : Fin k → Fin (k+1) → ℕ) :
    (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) →
    0 < maximin_share (v 0) (k+2) → 0 < maximin_share (v (Fin.succ 0)) (k+2) →
    (∀ i, Pairwise fun j l => Disjoint (B i j) (B i l)) →
    (∀ i j, 0 < q i j ∧ 2*q i j ≤ (B i j).card + 1 ∧
      ∀ S ⊆ B i j, S.card = q i j →
        (1/2 : ℝ) * maximin_share (v i.succ.succ) (k+2) ≤ v i.succ.succ S) →
    ∃ σ : Fin m → Fin (k+2), ∀ i,
      (1/2 : ℝ) * maximin_share (v i) (k+2) ≤ v i (bundle_of σ i) := by
  intro hv hpos0 hpos1 hB_disj hq
  have hk2_pos : 0 < k + 2 := by omega
  have hv0_empty : v 0 ∅ = 0 := (hv 0).1
  have hv0_mono : is_monotone_valuation (v 0) := (hv 0).2.1
  have hv0_sub : ∀ S T, v 0 (S ∪ T) ≤ v 0 S + v 0 T := (hv 0).2.2
  have hv1_empty : v (Fin.succ 0) ∅ = 0 := (hv (Fin.succ 0)).1
  have hv1_mono : is_monotone_valuation (v (Fin.succ 0)) := (hv (Fin.succ 0)).2.1
  have hv1_sub : ∀ S T, v (Fin.succ 0) (S ∪ T) ≤ v (Fin.succ 0) S + v (Fin.succ 0) T := (hv (Fin.succ 0)).2.2
  obtain ⟨P0, hP0⟩ := subadditive_mms_two_free_quota_exists_partition hk2_pos hv0_empty hv0_mono hpos0
  obtain ⟨P1, hP1⟩ := subadditive_mms_two_free_quota_exists_partition hk2_pos hv1_empty hv1_mono hpos1
  let X : Fin (k+2) → Finset (Fin m) := fun j => bundle_of P0 j
  let Y : Fin (k+2) → Finset (Fin m) := fun j => bundle_of P1 j
  let U : Finset (Fin m) → Prop := fun S => (1/2 : ℝ) * maximin_share (v 0) (k+2) ≤ v 0 S
  let V : Finset (Fin m) → Prop := fun T => (1/2 : ℝ) * maximin_share (v (Fin.succ 0)) (k+2) ≤ v (Fin.succ 0) T
  have hq_cond : ∀ i j, 0 < q i j ∧ 2 * q i j ≤ (B i j).card + 1 := fun i j => ⟨(hq i j).1, (hq i j).2.1⟩
  have hX_disj : Pairwise fun j l => Disjoint (X j) (X l) := subadditive_mms_two_free_quota_pairwise_disjoint P0
  have hY_disj : Pairwise fun j l => Disjoint (Y j) (Y l) := subadditive_mms_two_free_quota_pairwise_disjoint P1
  have hU_empty : ¬ U ∅ := by
    intro hu
    have : (1/2 : ℝ) * maximin_share (v 0) (k+2) ≤ 0 := by
      calc (1/2 : ℝ) * maximin_share (v 0) (k+2) ≤ v 0 ∅ := hu
      _ = 0 := hv0_empty
    linarith
  have hV_empty : ¬ V ∅ := by
    intro hv_
    have : (1/2 : ℝ) * maximin_share (v (Fin.succ 0)) (k+2) ≤ 0 := by
      calc (1/2 : ℝ) * maximin_share (v (Fin.succ 0)) (k+2) ≤ v (Fin.succ 0) ∅ := hv_
      _ = 0 := hv1_empty
    linarith
  have hU_split : ∀ j T, T ⊆ X j → U T ∨ U (X j \ T) := fun j T hT =>
    subadditive_mms_two_free_quota_split_half (v 0) hv0_sub (X j) T hT (maximin_share (v 0) (k+2)) (hP0 j)
  have hV_split : ∀ j T, T ⊆ Y j → V T ∨ V (Y j \ T) := fun j T hT =>
    subadditive_mms_two_free_quota_split_half (v (Fin.succ 0)) hv1_sub (Y j) T hT (maximin_share (v (Fin.succ 0)) (k+2)) (hP1 j)
  obtain ⟨A, S, T, hUS, hVT, hST, hAA, hA_prop⟩ :=
    mms_two_free_quota_selection k B q X Y U V hq_cond hB_disj hX_disj hY_disj hU_empty hV_empty hU_split hV_split
  let σ := subadditive_mms_two_free_quota_sigma S T A
  use σ
  intro i
  have hAS : ∀ j, Disjoint (A j) S := fun j => (hA_prop j).1
  have hAT : ∀ j, Disjoint (A j) T := fun j => (hA_prop j).2.1
  refine Fin.cases ?_ ?_ i
  · -- i = 0
    have hS_sub : S ⊆ bundle_of σ 0 := subadditive_mms_two_free_quota_subset_zero S T A
    have h_mono : v 0 S ≤ v 0 (bundle_of σ 0) := hv0_mono.2 S (bundle_of σ 0) hS_sub
    exact le_trans hUS h_mono
  · intro i1
    refine Fin.cases ?_ ?_ i1
    · -- i = 1
      have hT_sub : T ⊆ bundle_of σ (Fin.succ 0) := subadditive_mms_two_free_quota_subset_one S T A hST
      have h_mono : v (Fin.succ 0) T ≤ v (Fin.succ 0) (bundle_of σ (Fin.succ 0)) :=
        hv1_mono.2 T (bundle_of σ (Fin.succ 0)) hT_sub
      exact le_trans hVT h_mono
    · intro j
      -- i = j.succ.succ
      have hAj_sub : A j ⊆ bundle_of σ j.succ.succ :=
        subadditive_mms_two_free_quota_subset_succ_succ S T A hAS hAT hAA j
      have hvj_mono : is_monotone_valuation (v j.succ.succ) := (hv j.succ.succ).2.1
      have h_mono : v j.succ.succ (A j) ≤ v j.succ.succ (bundle_of σ j.succ.succ) :=
        hvj_mono.2 (A j) (bundle_of σ j.succ.succ) hAj_sub
      obtain ⟨l, hAj_B, hAj_card⟩ := (hA_prop j).2.2
      have h_quota := (hq j l).2.2 (A j) hAj_B hAj_card
      exact le_trans h_quota h_mono
