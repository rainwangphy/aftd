import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPmmsFair
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.SingletonRivalLemma
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# pmms_exists_monotone_goods_le_succ_agents

Topic: fair_division   Node: 5e89448d9dff

Provenance: formalization of a published result. Source: arXiv:2612.14349, Theorem 1.

For all natural numbers n ≥ 1 and m ≤ n + 1 and every profile v : Fin n → Finset (Fin m) → ℝ of monotone valuations (each v i is Monotone; no normalisation v(∅) = 0 and no nonnegativity is assumed), there is a complete allocation σ : Fin m → Fin n of the m goods to the n agents that is PMMS for every agent: is_pmms_fair v σ i holds for all i : Fin n.
-/

open Classical in
lemma pmms_exists_monotone_goods_le_succ_agents_pmms_le_three
    {m : ℕ} (v : Finset (Fin m) → ℝ) (hv : Monotone v)
    (U A : Finset (Fin m)) (hcard : U.card ≤ 3)
    (hA : ∀ x ∈ U, v {x} ≤ v A) :
    pairwise_maximin_share v U ≤ v A := by
  rw [pairwise_maximin_share]
  haveI : Nonempty { T : Finset (Fin m) // T ⊆ U } := ⟨⟨∅, Finset.empty_subset _⟩⟩
  apply ciSup_le
  intro T
  have hTU : (T : Finset (Fin m)) ⊆ U := T.2
  have hsum : (T : Finset (Fin m)).card + (U \ (T : Finset (Fin m))).card = U.card := by
    have := Finset.card_sdiff_add_card_eq_card hTU
    omega
  have hsmall : (T : Finset (Fin m)).card ≤ 1 ∨ (U \ (T : Finset (Fin m))).card ≤ 1 := by omega
  rcases hsmall with h | h
  · calc min (v (T : Finset (Fin m))) (v (U \ (T : Finset (Fin m))))
        ≤ v (T : Finset (Fin m)) := min_le_left _ _
      _ ≤ v A := by
          rcases Nat.eq_zero_or_pos (T : Finset (Fin m)).card with h0 | h1
          · have hT0 : (T : Finset (Fin m)) = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hT0]
            exact hv (Finset.empty_subset A)
          · have h1' : (T : Finset (Fin m)).card = 1 := by omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1'
            rw [hx]
            exact hA x (hTU (by rw [hx]; exact Finset.mem_singleton_self x))
  · calc min (v (T : Finset (Fin m))) (v (U \ (T : Finset (Fin m))))
        ≤ v (U \ (T : Finset (Fin m))) := min_le_right _ _
      _ ≤ v A := by
          rcases Nat.eq_zero_or_pos (U \ (T : Finset (Fin m))).card with h0 | h1
          · have hD0 : U \ (T : Finset (Fin m)) = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hD0]
            exact hv (Finset.empty_subset A)
          · have h1' : (U \ (T : Finset (Fin m))).card = 1 := by omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1'
            rw [hx]
            exact hA x (Finset.mem_sdiff.mp (by rw [hx]; exact Finset.mem_singleton_self x)).1

noncomputable def pmms_exists_monotone_goods_le_succ_agents_agentAt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : Fin n :=
  if h : k < n then ⟨k, h⟩ else ⟨0, by omega⟩

noncomputable def pmms_exists_monotone_goods_le_succ_agents_last {n : ℕ} (hn : 1 ≤ n) : Fin n := ⟨n - 1, by omega⟩

noncomputable def pmms_exists_monotone_goods_le_succ_agents_pickMax {n : ℕ}
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (i : Fin n) (S : Finset (Fin (n+1))) : Fin (n+1) :=
  if h : S.Nonempty then
    Classical.choose (Finset.exists_max_image S (fun x => v i {x}) h)
  else ⟨0, Nat.succ_pos n⟩

noncomputable def pmms_exists_monotone_goods_le_succ_agents_rem {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) : ℕ → Finset (Fin (n+1))
  | 0 => Finset.univ
  | (k+1) => pmms_exists_monotone_goods_le_succ_agents_rem hn v k \
      {pmms_exists_monotone_goods_le_succ_agents_pickMax v (pmms_exists_monotone_goods_le_succ_agents_agentAt hn k) (pmms_exists_monotone_goods_le_succ_agents_rem hn v k)}

noncomputable def pmms_exists_monotone_goods_le_succ_agents_g {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (k : ℕ) : Fin (n+1) :=
  pmms_exists_monotone_goods_le_succ_agents_pickMax v (pmms_exists_monotone_goods_le_succ_agents_agentAt hn k) (pmms_exists_monotone_goods_le_succ_agents_rem hn v k)

lemma pmms_exists_monotone_goods_le_succ_agents_pickMax_mem {n : ℕ}
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (i : Fin n) (S : Finset (Fin (n+1))) (hS : S.Nonempty) :
    pmms_exists_monotone_goods_le_succ_agents_pickMax v i S ∈ S := by
  unfold pmms_exists_monotone_goods_le_succ_agents_pickMax; rw [dif_pos hS]
  exact (Classical.choose_spec (Finset.exists_max_image S (fun x => v i {x}) hS)).1

lemma pmms_exists_monotone_goods_le_succ_agents_pickMax_max {n : ℕ}
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (i : Fin n) (S : Finset (Fin (n+1))) (hS : S.Nonempty) :
    ∀ x ∈ S, v i {x} ≤ v i {pmms_exists_monotone_goods_le_succ_agents_pickMax v i S} := by
  unfold pmms_exists_monotone_goods_le_succ_agents_pickMax; rw [dif_pos hS]
  exact (Classical.choose_spec (Finset.exists_max_image S (fun x => v i {x}) hS)).2

lemma pmms_exists_monotone_goods_le_succ_agents_rem_succ {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (k : ℕ) :
    pmms_exists_monotone_goods_le_succ_agents_rem hn v (k+1) =
      pmms_exists_monotone_goods_le_succ_agents_rem hn v k \ {pmms_exists_monotone_goods_le_succ_agents_g hn v k} := by
  simp only [pmms_exists_monotone_goods_le_succ_agents_rem, pmms_exists_monotone_goods_le_succ_agents_g]

lemma pmms_exists_monotone_goods_le_succ_agents_rem_succ_subset {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (k : ℕ) :
    pmms_exists_monotone_goods_le_succ_agents_rem hn v (k+1) ⊆ pmms_exists_monotone_goods_le_succ_agents_rem hn v k := by
  rw [pmms_exists_monotone_goods_le_succ_agents_rem_succ]; exact Finset.sdiff_subset

lemma pmms_exists_monotone_goods_le_succ_agents_rem_card {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) :
    ∀ k ≤ n + 1, (pmms_exists_monotone_goods_le_succ_agents_rem hn v k).card = n + 1 - k := by
  intro k
  induction k with
  | zero => intro _; simp [pmms_exists_monotone_goods_le_succ_agents_rem]
  | succ k ih =>
    intro hk
    have hcard : (pmms_exists_monotone_goods_le_succ_agents_rem hn v k).card = n + 1 - k := ih (by omega)
    have hpos : 0 < (pmms_exists_monotone_goods_le_succ_agents_rem hn v k).card := by omega
    have hne : (pmms_exists_monotone_goods_le_succ_agents_rem hn v k).Nonempty := Finset.card_pos.mp hpos
    have hmem : pmms_exists_monotone_goods_le_succ_agents_g hn v k ∈ pmms_exists_monotone_goods_le_succ_agents_rem hn v k := by
      unfold pmms_exists_monotone_goods_le_succ_agents_g
      exact pmms_exists_monotone_goods_le_succ_agents_pickMax_mem v _ _ hne
    rw [pmms_exists_monotone_goods_le_succ_agents_rem_succ, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hmem, hcard]
    omega

lemma pmms_exists_monotone_goods_le_succ_agents_rem_anti {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) :
    ∀ {k j : ℕ}, k ≤ j → pmms_exists_monotone_goods_le_succ_agents_rem hn v j ⊆ pmms_exists_monotone_goods_le_succ_agents_rem hn v k := by
  intro k j h
  induction j with
  | zero =>
      have hk0 : k = 0 := by omega
      rw [hk0]
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · subst heq; exact subset_rfl
      · exact (pmms_exists_monotone_goods_le_succ_agents_rem_succ_subset hn v j).trans (ih (by omega))

lemma pmms_exists_monotone_goods_le_succ_agents_g_mem {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) {k : ℕ} (hk : k ≤ n) :
    pmms_exists_monotone_goods_le_succ_agents_g hn v k ∈ pmms_exists_monotone_goods_le_succ_agents_rem hn v k := by
  have hpos : 0 < (pmms_exists_monotone_goods_le_succ_agents_rem hn v k).card := by
    have := pmms_exists_monotone_goods_le_succ_agents_rem_card hn v k (by omega); omega
  unfold pmms_exists_monotone_goods_le_succ_agents_g
  exact pmms_exists_monotone_goods_le_succ_agents_pickMax_mem v _ _ (Finset.card_pos.mp hpos)

lemma pmms_exists_monotone_goods_le_succ_agents_g_max {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) {k : ℕ} (hk : k ≤ n)
    {x : Fin (n+1)} (hx : x ∈ pmms_exists_monotone_goods_le_succ_agents_rem hn v k) :
    v (pmms_exists_monotone_goods_le_succ_agents_agentAt hn k) {x} ≤
      v (pmms_exists_monotone_goods_le_succ_agents_agentAt hn k) {pmms_exists_monotone_goods_le_succ_agents_g hn v k} := by
  have hpos : 0 < (pmms_exists_monotone_goods_le_succ_agents_rem hn v k).card := by
    have := pmms_exists_monotone_goods_le_succ_agents_rem_card hn v k (by omega); omega
  unfold pmms_exists_monotone_goods_le_succ_agents_g
  exact pmms_exists_monotone_goods_le_succ_agents_pickMax_max v _ _ (Finset.card_pos.mp hpos) x hx

lemma pmms_exists_monotone_goods_le_succ_agents_g_ne {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) {k j : ℕ} (hkj : k < j) (hj : j ≤ n) :
    pmms_exists_monotone_goods_le_succ_agents_g hn v k ≠ pmms_exists_monotone_goods_le_succ_agents_g hn v j := by
  intro h
  have hmemj : pmms_exists_monotone_goods_le_succ_agents_g hn v j ∈ pmms_exists_monotone_goods_le_succ_agents_rem hn v j :=
    pmms_exists_monotone_goods_le_succ_agents_g_mem hn v hj
  have hsub : pmms_exists_monotone_goods_le_succ_agents_rem hn v j ⊆ pmms_exists_monotone_goods_le_succ_agents_rem hn v (k+1) :=
    pmms_exists_monotone_goods_le_succ_agents_rem_anti hn v (by omega)
  have hmem := hsub hmemj
  rw [pmms_exists_monotone_goods_le_succ_agents_rem_succ, Finset.mem_sdiff, Finset.mem_singleton] at hmem
  exact hmem.2 h.symm

lemma pmms_exists_monotone_goods_le_succ_agents_rem_eq_image {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) :
    ∀ k, pmms_exists_monotone_goods_le_succ_agents_rem hn v k =
      Finset.univ \ (Finset.range k).image (pmms_exists_monotone_goods_le_succ_agents_g hn v) := by
  intro k
  induction k with
  | zero => simp [pmms_exists_monotone_goods_le_succ_agents_rem]
  | succ k ih =>
      rw [pmms_exists_monotone_goods_le_succ_agents_rem_succ, ih, Finset.range_add_one, Finset.image_insert]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
      tauto

lemma pmms_exists_monotone_goods_le_succ_agents_uniq {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) {x : Fin (n+1)}
    (hx : x ∈ (Finset.range (n-1)).image (pmms_exists_monotone_goods_le_succ_agents_g hn v)) :
    ∃! a, a ∈ Finset.range (n-1) ∧ pmms_exists_monotone_goods_le_succ_agents_g hn v a = x := by
  obtain ⟨a, ha, hga⟩ := Finset.mem_image.mp hx
  refine ⟨a, ⟨ha, hga⟩, ?_⟩
  intro b hb
  obtain ⟨hb1, hb2⟩ := hb
  by_contra hne
  have hge : pmms_exists_monotone_goods_le_succ_agents_g hn v b = pmms_exists_monotone_goods_le_succ_agents_g hn v a := hb2.trans hga.symm
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (pmms_exists_monotone_goods_le_succ_agents_g_ne hn v h (by have := Finset.mem_range.mp ha; omega)) hge
  · exact (pmms_exists_monotone_goods_le_succ_agents_g_ne hn v h (by have := Finset.mem_range.mp hb1; omega)) hge.symm

noncomputable def pmms_exists_monotone_goods_le_succ_agents_sigma {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) : Fin (n+1) → Fin n :=
  fun x =>
    if hx : x ∈ (Finset.range (n-1)).image (pmms_exists_monotone_goods_le_succ_agents_g hn v) then
      Fin.castLE (Nat.sub_le n 1)
        ⟨Finset.choose (fun k => pmms_exists_monotone_goods_le_succ_agents_g hn v k = x) (Finset.range (n-1))
            (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hx),
          Finset.mem_range.mp (Finset.choose_spec (p := fun k => pmms_exists_monotone_goods_le_succ_agents_g hn v k = x)
            (Finset.range (n-1)) (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hx)).1⟩
    else pmms_exists_monotone_goods_le_succ_agents_last hn

lemma pmms_exists_monotone_goods_le_succ_agents_sigma_g {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (k : Fin (n-1)) :
    pmms_exists_monotone_goods_le_succ_agents_sigma hn v (pmms_exists_monotone_goods_le_succ_agents_g hn v k.val) =
      Fin.castLE (Nat.sub_le n 1) k := by
  have hmem : pmms_exists_monotone_goods_le_succ_agents_g hn v k.val ∈
      (Finset.range (n-1)).image (pmms_exists_monotone_goods_le_succ_agents_g hn v) :=
    Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.2, rfl⟩
  unfold pmms_exists_monotone_goods_le_succ_agents_sigma
  rw [dif_pos hmem]
  congr 1
  apply Fin.ext
  simp only
  have hspec := Finset.choose_spec (p := fun a => pmms_exists_monotone_goods_le_succ_agents_g hn v a = pmms_exists_monotone_goods_le_succ_agents_g hn v k.val)
    (Finset.range (n-1)) (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hmem)
  have hkn : k.val ≤ n := by have := k.2; omega
  have hbnd : Finset.choose (fun a => pmms_exists_monotone_goods_le_succ_agents_g hn v a = pmms_exists_monotone_goods_le_succ_agents_g hn v k.val)
      (Finset.range (n-1)) (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hmem) ≤ n := by
    have := Finset.mem_range.mp hspec.1; omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (pmms_exists_monotone_goods_le_succ_agents_g_ne hn v h hkn) hspec.2
  · exact (pmms_exists_monotone_goods_le_succ_agents_g_ne hn v h hbnd) hspec.2.symm

lemma pmms_exists_monotone_goods_le_succ_agents_sigma_of_mem {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) {x : Fin (n+1)}
    (hx : x ∈ (Finset.range (n-1)).image (pmms_exists_monotone_goods_le_succ_agents_g hn v)) :
    ∃ a : Fin (n-1), pmms_exists_monotone_goods_le_succ_agents_sigma hn v x = Fin.castLE (Nat.sub_le n 1) a ∧
      pmms_exists_monotone_goods_le_succ_agents_g hn v a.val = x := by
  unfold pmms_exists_monotone_goods_le_succ_agents_sigma
  rw [dif_pos hx]
  exact ⟨⟨Finset.choose (fun k => pmms_exists_monotone_goods_le_succ_agents_g hn v k = x) (Finset.range (n-1))
      (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hx),
    Finset.mem_range.mp (Finset.choose_spec (p := fun k => pmms_exists_monotone_goods_le_succ_agents_g hn v k = x)
      (Finset.range (n-1)) (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hx)).1⟩, rfl,
    (Finset.choose_spec (p := fun k => pmms_exists_monotone_goods_le_succ_agents_g hn v k = x)
      (Finset.range (n-1)) (pmms_exists_monotone_goods_le_succ_agents_uniq hn v hx)).2⟩

lemma pmms_exists_monotone_goods_le_succ_agents_sigma_of_notMem {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) {x : Fin (n+1)}
    (hx : x ∉ (Finset.range (n-1)).image (pmms_exists_monotone_goods_le_succ_agents_g hn v)) :
    pmms_exists_monotone_goods_le_succ_agents_sigma hn v x = pmms_exists_monotone_goods_le_succ_agents_last hn := by
  unfold pmms_exists_monotone_goods_le_succ_agents_sigma
  rw [dif_neg hx]

lemma pmms_exists_monotone_goods_le_succ_agents_agentAt_eq_castLE {n : ℕ} (hn : 1 ≤ n) (k : Fin (n-1)) :
    pmms_exists_monotone_goods_le_succ_agents_agentAt hn k.val = Fin.castLE (Nat.sub_le n 1) k := by
  unfold pmms_exists_monotone_goods_le_succ_agents_agentAt
  rw [dif_pos (show k.val < n by have := k.2; omega)]
  exact Fin.ext rfl

lemma pmms_exists_monotone_goods_le_succ_agents_bundle_draft {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) (k : Fin (n-1)) :
    bundle_of (pmms_exists_monotone_goods_le_succ_agents_sigma hn v) (Fin.castLE (Nat.sub_le n 1) k) =
      {pmms_exists_monotone_goods_le_succ_agents_g hn v k.val} := by
  ext x
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_cases hx : x ∈ (Finset.range (n-1)).image (pmms_exists_monotone_goods_le_succ_agents_g hn v)
    · obtain ⟨a, ha, hag⟩ := pmms_exists_monotone_goods_le_succ_agents_sigma_of_mem hn v hx
      have heq : Fin.castLE (Nat.sub_le n 1) a = Fin.castLE (Nat.sub_le n 1) k := ha.symm.trans h
      have hak : a = k := Fin.castLE_injective (Nat.sub_le n 1) heq
      rw [← hag, hak]
    · have hlast : pmms_exists_monotone_goods_le_succ_agents_sigma hn v x = pmms_exists_monotone_goods_le_succ_agents_last hn :=
        pmms_exists_monotone_goods_le_succ_agents_sigma_of_notMem hn v hx
      rw [hlast] at h
      have hv2 := congrArg Fin.val h
      simp only [pmms_exists_monotone_goods_le_succ_agents_last, Fin.val_mk, Fin.val_castLE] at hv2
      omega
  · intro h
    rw [h]
    exact pmms_exists_monotone_goods_le_succ_agents_sigma_g hn v k

lemma pmms_exists_monotone_goods_le_succ_agents_bundle_last {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Finset (Fin (n+1)) → ℝ) :
    bundle_of (pmms_exists_monotone_goods_le_succ_agents_sigma hn v) (pmms_exists_monotone_goods_le_succ_agents_last hn) =
      pmms_exists_monotone_goods_le_succ_agents_rem hn v (n-1) := by
  ext x
  rw [pmms_exists_monotone_goods_le_succ_agents_rem_eq_image hn v (n-1)]
  simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · intro h hx
    obtain ⟨a, ha, hag⟩ := pmms_exists_monotone_goods_le_succ_agents_sigma_of_mem hn v hx
    rw [ha] at h
    have hv2 := congrArg Fin.val h
    simp only [pmms_exists_monotone_goods_le_succ_agents_last, Fin.val_mk, Fin.val_castLE] at hv2
    have := a.2
    omega
  · intro hx
    exact pmms_exists_monotone_goods_le_succ_agents_sigma_of_notMem hn v hx

theorem pmms_exists_monotone_goods_le_succ_agents (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n + 1)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, Monotone (v i)) :
    ∃ σ : Fin m → Fin n, ∀ i, is_pmms_fair v σ i := by
  by_cases hmle : m ≤ n
  · exact ⟨Fin.castLE hmle, fun i j hj => by
      apply singleton_rival_lemma (v i) (hv i) (bundle_of (Fin.castLE hmle) i) (bundle_of (Fin.castLE hmle) j)
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.castLE_injective hmle (ha.trans hb.symm)⟩
  · have hm : m = n + 1 := by omega
    subst hm
    refine ⟨pmms_exists_monotone_goods_le_succ_agents_sigma hn v, ?_⟩
    have hex : ∀ i : Fin n, i ≠ pmms_exists_monotone_goods_le_succ_agents_last hn →
        ∃ k : Fin (n-1), i = Fin.castLE (Nat.sub_le n 1) k := by
      intro i hi
      have h2 : i.val ≠ n - 1 := by
        intro h; exact hi (Fin.ext (by rw [pmms_exists_monotone_goods_le_succ_agents_last]; exact h))
      have h3 : i.val < n - 1 := by have := i.2; omega
      exact ⟨⟨i.val, h3⟩, Fin.ext rfl⟩
    intro i
    by_cases hi : i = pmms_exists_monotone_goods_le_succ_agents_last hn
    · rw [hi]
      intro j hj
      obtain ⟨k, hk⟩ := hex j hj
      rw [hk, pmms_exists_monotone_goods_le_succ_agents_bundle_last hn v,
        pmms_exists_monotone_goods_le_succ_agents_bundle_draft hn v k]
      apply singleton_rival_lemma (v (pmms_exists_monotone_goods_le_succ_agents_last hn)) (hv _) _ _
      simp
    · obtain ⟨k, hk⟩ := hex i hi
      rw [hk]
      intro j hj
      by_cases hj2 : j = pmms_exists_monotone_goods_le_succ_agents_last hn
      · rw [hj2, pmms_exists_monotone_goods_le_succ_agents_bundle_draft hn v k,
          pmms_exists_monotone_goods_le_succ_agents_bundle_last hn v]
        apply pmms_exists_monotone_goods_le_succ_agents_pmms_le_three (v (Fin.castLE (Nat.sub_le n 1) k)) (hv _)
        · have hdisj : Disjoint ({pmms_exists_monotone_goods_le_succ_agents_g hn v k.val} : Finset (Fin (n+1)))
              (pmms_exists_monotone_goods_le_succ_agents_rem hn v (n-1)) := by
            rw [Finset.disjoint_singleton_left, pmms_exists_monotone_goods_le_succ_agents_rem_eq_image hn v (n-1), Finset.mem_sdiff]
            exact fun h => h.2 (Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.2, rfl⟩)
          have hr : (pmms_exists_monotone_goods_le_succ_agents_rem hn v (n-1)).card = 2 := by
            have := pmms_exists_monotone_goods_le_succ_agents_rem_card hn v (n-1) (by omega); omega
          have hd := Finset.card_union_of_disjoint hdisj
          rw [hd, Finset.card_singleton, hr]
        · intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · rw [Finset.mem_singleton.mp hx1]
          · have hxsub : x ∈ pmms_exists_monotone_goods_le_succ_agents_rem hn v k.val :=
              pmms_exists_monotone_goods_le_succ_agents_rem_anti hn v (show k.val ≤ n - 1 by omega) hx2
            have hg := pmms_exists_monotone_goods_le_succ_agents_g_max hn v (k := k.val) (by omega) hxsub
            rwa [pmms_exists_monotone_goods_le_succ_agents_agentAt_eq_castLE hn k] at hg
      · obtain ⟨k', hk'⟩ := hex j hj2
        rw [hk', pmms_exists_monotone_goods_le_succ_agents_bundle_draft hn v k,
          pmms_exists_monotone_goods_le_succ_agents_bundle_draft hn v k']
        apply singleton_rival_lemma (v (Fin.castLE (Nat.sub_le n 1) k)) (hv _) _ _
        simp
