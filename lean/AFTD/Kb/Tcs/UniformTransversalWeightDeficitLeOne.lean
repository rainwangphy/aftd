import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.SupportColorCoverIffFamilyTransversal
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.UniformTransversalWeightDisjointUnion
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.SingleLeafOneRepresentativeWeight
import AFTD.Kb.Tcs.SupportMinimalCoverWeightSum
import AFTD.Kb.Tcs.F

/-!
# uniform_transversal_weight_deficit_le_one

Topic: combinatorics   Node: 6ac57e55c60c

Provenance: helper lemma. arXiv:2612.00371v1, Lemma 7.1 (components of deficit one: stars have weight at least σ(r) ≥ 1−exp(−1), triangles at least 11/16) with multiplicativity over components.

Let s be a positive natural number and H a finite family of s-element subsets of a finite type V whose deficit, the number of lists minus the transversal number (natural subtraction), is at most one. Then the minimal-transversal weight of H at normalization s is at least 1−exp(−1).
-/

namespace DeficitOneWeight
open Finset

local notation "Wt" => uniform_minimal_transversal_weight

open Classical in
set_option maxHeartbeats 1000000 in
theorem bridge {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (s : ℕ)
    (row : ι → Finset W) :
    uniform_minimal_transversal_weight s (univ.image row) =
      TransversalMoments.psi (univ : Finset ι) (fun S =>
        ((univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s) := by
  classical
  let sppt : W → Finset ι := fun c => univ.filter (fun i => c ∈ row i)
  let valid : Finset ι → Finset W := fun S => univ.filter (fun c : W => sppt c = S)
  let f : W → Finset ι × W := fun c => (sppt c, c)
  have hf : Function.Injective f := fun a b h => congrArg Prod.snd h
  let A := (univ : Finset ι).image (fun j => (univ : Finset (Finset ι × W)).filter
    (fun c => c.2 ∈ valid c.1 ∧ j ∈ id c.1))
  have hA : (univ.image row).image (fun E => E.image f) = A := by
    dsimp only [A]
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    ext ⟨S, c⟩
    simp only [Function.comp, mem_image, mem_filter, mem_univ, true_and, f, valid, sppt, id,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, h1, h2⟩
      subst h2
      refine ⟨h1, ?_⟩
      rw [← h1]
      simp [ha]
    · rintro ⟨h1, h2⟩
      refine ⟨c, ?_, h1, rfl⟩
      rw [← h1] at h2
      simpa using h2
  rw [← uniform_transversal_weight_injective_relabel s _ f hf, hA]
  have hhit (X : Finset (Finset ι × W)) :
      (∀ E ∈ A, (X ∩ E).Nonempty) ↔ ts1521_color_cover (univ : Finset ι) id valid X :=
    (support_color_cover_iff_family_transversal (univ : Finset ι) id valid X).symm
  unfold uniform_minimal_transversal_weight
  dsimp only
  simp_rw [hhit]
  rw [support_minimal_cover_weight_sum]
  unfold TransversalMoments.psi
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.prod_congr rfl
  intro i hi
  simp only [valid, sppt]
  ring

theorem single_weight {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (B : Finset V) (hB : B.card = s) : uniform_minimal_transversal_weight s {B} = 1 := by
  classical
  unfold uniform_minimal_transversal_weight
  dsimp only
  have hfil : (univ : Finset (Finset V)).filter (fun T => (∀ B' ∈ ({B} : Finset (Finset V)),
      (T ∩ B').Nonempty) ∧ ∀ U ⊂ T, ¬ ∀ B' ∈ ({B} : Finset (Finset V)), (U ∩ B').Nonempty) =
      B.image (fun v => ({v} : Finset V)) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq, mem_image]
    constructor
    · rintro ⟨⟨v, hv⟩, hmin⟩
      rw [mem_inter] at hv
      refine ⟨v, hv.2, ?_⟩
      by_contra hne
      have hss : ({v} : Finset V) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hv.1, hne⟩
      exact hmin _ hss ⟨v, mem_inter.2 ⟨mem_singleton_self v, hv.2⟩⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, mem_inter.2 ⟨mem_singleton_self v, hv⟩⟩, ?_⟩
      intro U hU ⟨w, hw⟩
      have hUe : U = ∅ := by
        rcases Finset.subset_singleton_iff.1 hU.1 with h | h
        · exact h
        · exact absurd h hU.ne
      rw [hUe] at hw
      simp at hw
  rw [hfil, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  simp only [card_singleton, pow_one, sum_const, hB, nsmul_eq_mul]
  have : (s : ℝ) ≠ 0 := by positivity
  field_simp

theorem disjoint_family_weight {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (L : Finset (Finset V)) (hL : ∀ B ∈ L, B.card = s)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id) :
    uniform_minimal_transversal_weight s L = 1 := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    unfold uniform_minimal_transversal_weight
    dsimp only
    have : (univ : Finset (Finset V)).filter (fun T => (∀ B' ∈ (∅ : Finset (Finset V)),
        (T ∩ B').Nonempty) ∧ ∀ U ⊂ T, ¬ ∀ B' ∈ (∅ : Finset (Finset V)), (U ∩ B').Nonempty) = {∅} := by
      ext T
      simp only [mem_filter, mem_univ, true_and, notMem_empty, false_imp_iff, implies_true,
        not_true_eq_false, imp_false, mem_singleton]
      constructor
      · intro h
        by_contra hne
        exact h ∅ (Finset.ssubset_iff_subset_ne.2 ⟨Finset.empty_subset _, Ne.symm hne⟩)
      · rintro rfl U hU
        exact absurd (Finset.subset_empty.1 hU.1) hU.ne
    rw [this]
    simp
  | insert B L hBL ih =>
    have hne : ∀ E ∈ ({B} : Finset (Finset V)) ∪ L, E.Nonempty := by
      intro E hE
      apply Finset.card_pos.1
      rw [hL E (by simpa using hE)]
      exact hs
    have hcross : ∀ A ∈ ({B} : Finset (Finset V)), ∀ C ∈ L, Disjoint A C := by
      intro A hA C hC
      rw [mem_singleton] at hA
      subst hA
      exact hdis (by simp) (by simp [hC]) (fun h => hBL (h ▸ hC))
    have hins : insert B L = {B} ∪ L := by
      ext E; simp
    rw [hins, uniform_transversal_weight_disjoint_union _ _ hne hcross s,
      single_weight s hs B (hL B (by simp)),
      ih (fun E hE => hL E (by simp [hE])) (hdis.subset (by simp)), one_mul]


theorem leaf_induction {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (F0 : Finset (Finset V)) (hF0 : ∀ E ∈ F0, E.Nonempty)
    (L : Finset (Finset V)) (hL : ∀ B ∈ L, B.card = s)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id)
    (hcross : ∀ B ∈ L, ∀ E ∈ F0, Disjoint B E) :
    ∀ X : Finset V,
      Wt s F0 + (Wt s (insert (X \ L.biUnion id) F0) - Wt s F0) *
          ∏ B ∈ L, (1 - ((X ∩ B).card : ℝ) / s) ≤ Wt s (L ∪ insert X F0) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro X
    simp
  | insert B L hBL ih =>
    intro X
    have hLs : ∀ B' ∈ L, B'.card = s := fun B' h => hL B' (mem_insert_of_mem h)
    have hLdis : (L : Set (Finset V)).PairwiseDisjoint id := hdis.subset (by simp)
    have hLcross : ∀ B' ∈ L, ∀ E ∈ F0, Disjoint B' E :=
      fun B' h => hcross B' (mem_insert_of_mem h)
    have ih' := ih hLs hLdis hLcross (X \ B)
    have hBs : B.card = s := hL B (mem_insert_self _ _)
    have hBL' : ∀ B' ∈ L, Disjoint B' B := by
      intro B' h
      exact hdis (by simp [h]) (by simp) (fun h' => hBL (h' ▸ h))
    have hBF : ∀ E ∈ F0, Disjoint E B := fun E h => (hcross B (mem_insert_self _ _) E h).symm
    have hWL : Wt s (L ∪ F0) = Wt s F0 := by
      rw [uniform_transversal_weight_disjoint_union L F0 (by
        intro E hE
        rcases mem_union.1 hE with h | h
        · exact Finset.card_pos.1 (by rw [hLs E h]; exact hs)
        · exact hF0 E h) hLcross s, disjoint_family_weight s hs L hLs hLdis, one_mul]
    have hsd : ∀ E : Finset V, Disjoint E B → E \ B = E :=
      fun E h => Finset.sdiff_eq_self_iff_disjoint.2 h
    have hsg : ∀ (E : Finset V) (c : V), c ∈ B → Disjoint E B → Disjoint E {c} :=
      fun E c hc h => Finset.disjoint_singleton_right.2 (fun h' => Finset.disjoint_left.1 h h' hc)
    have hval_in : ∀ c ∈ B, c ∈ X →
        TransversalLeaf.value s (L ∪ insert X F0) B {c} = Wt s F0 := by
      intro c hc hcX
      unfold TransversalLeaf.value
      rw [← hWL]
      congr 1
      ext E
      unfold TransversalLeaf.residual
      simp only [mem_image, mem_filter, mem_union, mem_insert]
      constructor
      · rintro ⟨E0, ⟨h | h | h, hd⟩, rfl⟩
        · rw [hsd E0 (hBL' E0 h)]; exact Or.inl h
        · rw [h] at hd
          exact absurd hcX (Finset.disjoint_singleton_right.1 hd)
        · rw [hsd E0 (hBF E0 h)]; exact Or.inr h
      · rintro (h | h)
        · exact ⟨E, ⟨Or.inl h, hsg E c hc (hBL' E h)⟩, hsd E (hBL' E h)⟩
        · exact ⟨E, ⟨Or.inr (Or.inr h), hsg E c hc (hBF E h)⟩, hsd E (hBF E h)⟩
    have hval_out : ∀ c ∈ B, c ∉ X →
        TransversalLeaf.value s (L ∪ insert X F0) B {c} = Wt s (L ∪ insert (X \ B) F0) := by
      intro c hc hcX
      unfold TransversalLeaf.value
      congr 1
      ext E
      unfold TransversalLeaf.residual
      simp only [mem_image, mem_filter, mem_union, mem_insert]
      constructor
      · rintro ⟨E0, ⟨h | h | h, hd⟩, rfl⟩
        · rw [hsd E0 (hBL' E0 h)]; exact Or.inl h
        · rw [h]; exact Or.inr (Or.inl rfl)
        · rw [hsd E0 (hBF E0 h)]; exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact ⟨E, ⟨Or.inl h, hsg E c hc (hBL' E h)⟩, hsd E (hBL' E h)⟩
        · exact ⟨X, ⟨Or.inr (Or.inl rfl), Finset.disjoint_singleton_right.2 hcX⟩, h.symm⟩
        · exact ⟨E, ⟨Or.inr (Or.inr h), hsg E c hc (hBF E h)⟩, hsd E (hBF E h)⟩
    have h1 := single_leaf_one_representative_weight s hs (L ∪ insert X F0) B hBs
    rw [Finset.insert_union]
    refine le_trans ?_ h1
    rw [← Finset.sum_filter_add_sum_filter_not B (fun c => c ∈ X),
      Finset.sum_congr rfl (fun c hc => hval_in c (mem_filter.1 hc).1 (mem_filter.1 hc).2),
      Finset.sum_congr rfl (fun c hc => hval_out c (mem_filter.1 hc).1 (mem_filter.1 hc).2)]
    simp only [sum_const, nsmul_eq_mul]
    have hk : B.filter (fun c => c ∈ X) = X ∩ B := by
      ext c; simp [and_comm]
    have hcount : ((B.filter (fun c => c ∈ X)).card : ℝ) + ((B.filter (fun c => c ∉ X)).card : ℝ)
        = s := by
      have := Finset.card_filter_add_card_filter_not (s := B) (fun c => c ∈ X)
      rw [hBs] at this
      exact_mod_cast this
    rw [hk] at hcount ⊢
    have hbU : (insert B L).biUnion id = B ∪ L.biUnion id := by
      rw [Finset.biUnion_insert]; rfl
    have hXs : X \ (insert B L).biUnion id = (X \ B) \ L.biUnion id := by
      rw [hbU]
      ext c
      simp only [mem_sdiff, mem_union, not_or]
      tauto
    have hprod : ∏ B' ∈ L, (1 - (((X \ B) ∩ B').card : ℝ) / s) =
        ∏ B' ∈ L, (1 - ((X ∩ B').card : ℝ) / s) := by
      apply Finset.prod_congr rfl
      intro B' hB'
      have : (X \ B) ∩ B' = X ∩ B' := by
        ext c
        simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, fun h => Finset.disjoint_left.1 (hBL' B' hB') h3 h⟩, h3⟩
      rw [this]
    rw [hprod] at ih'
    rw [hXs, Finset.prod_insert hBL]
    have hs0 : (0:ℝ) < s := by exact_mod_cast hs
    have hkle : ((X ∩ B).card : ℝ) ≤ s := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := X) (s₂ := B))
      rw [hBs] at this
      exact_mod_cast this
    set k : ℝ := ((X ∩ B).card : ℝ) with hkdef
    set b : ℝ := ((B.filter (fun c => c ∉ X)).card : ℝ) with hbdef
    set P : ℝ := ∏ B' ∈ L, (1 - ((X ∩ B').card : ℝ) / s) with hPdef
    set w : ℝ := Wt s F0 with hwdef
    set vL : ℝ := Wt s (insert ((X \ B) \ L.biUnion id) F0) with hvdef
    set R : ℝ := Wt s (L ∪ insert (X \ B) F0) with hRdef
    have hb : b = s - k := by linarith
    have hb0 : 0 ≤ b := by rw [hbdef]; positivity
    rw [le_div_iff₀ hs0]
    have h2 : b * (w + (vL - w) * P) ≤ b * R := mul_le_mul_of_nonneg_left ih' hb0
    have h3 : (w + (vL - w) * ((1 - k / s) * P)) * s = k * w + b * (w + (vL - w) * P) := by
      rw [hb]
      field_simp
      ring
    linarith

theorem hit_bound {V : Type*} [Fintype V] [DecidableEq V] (H G : Finset (Finset V))
    (hne : ∀ E ∈ H, E.Nonempty) (T : Finset V) (hT : ∀ E ∈ G, (T ∩ E).Nonempty) :
    finset_transversal_number H ≤ T.card + (H \ G).card := by
  classical
  choose f hf using hne
  have hT' : ∀ S ∈ H, ((T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)) ∩ S).Nonempty := by
    intro S hS
    by_cases hSG : S ∈ G
    · obtain ⟨v, hv⟩ := hT S hSG
      rw [Finset.mem_inter] at hv
      exact ⟨v, Finset.mem_inter.2 ⟨Finset.mem_union_left _ hv.1, hv.2⟩⟩
    · refine ⟨f S hS, Finset.mem_inter.2 ⟨Finset.mem_union_right _ ?_, hf S hS⟩⟩
      exact Finset.mem_image.2 ⟨⟨S, Finset.mem_sdiff.2 ⟨hS, hSG⟩⟩, Finset.mem_attach _ _, rfl⟩
  have h1 : finset_transversal_number H ≤ (T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)).card :=
    Nat.sInf_le ⟨_, hT', rfl⟩
  have h2 : (T ∪ (H \ G).attach.image
      (fun E => f E.1 (Finset.mem_sdiff.1 E.2).1)).card ≤ T.card + (H \ G).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_image_le.trans (by rw [Finset.card_attach])
  exact h1.trans h2


theorem single_weight_card {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ)
    (B : Finset V) : Wt s {B} = (B.card : ℝ) / s := by
  classical
  unfold uniform_minimal_transversal_weight
  dsimp only
  have hfil : (univ : Finset (Finset V)).filter (fun T => (∀ B' ∈ ({B} : Finset (Finset V)),
      (T ∩ B').Nonempty) ∧ ∀ U ⊂ T, ¬ ∀ B' ∈ ({B} : Finset (Finset V)), (U ∩ B').Nonempty) =
      B.image (fun v => ({v} : Finset V)) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq, mem_image]
    constructor
    · rintro ⟨⟨v, hv⟩, hmin⟩
      rw [mem_inter] at hv
      refine ⟨v, hv.2, ?_⟩
      by_contra hne
      have hss : ({v} : Finset V) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hv.1, hne⟩
      exact hmin _ hss ⟨v, mem_inter.2 ⟨mem_singleton_self v, hv.2⟩⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, mem_inter.2 ⟨mem_singleton_self v, hv⟩⟩, ?_⟩
      intro U hU ⟨w, hw⟩
      have hUe : U = ∅ := by
        rcases Finset.subset_singleton_iff.1 hU.1 with h | h
        · exact h
        · exact absurd h hU.ne
      rw [hUe] at hw
      simp at hw
  rw [hfil, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul]
  ring

theorem empty_weight {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) :
    Wt s (∅ : Finset (Finset V)) = 1 :=
  disjoint_family_weight s hs ∅ (by simp) (by simp)

theorem star_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (H : Finset (Finset V)) (hu : ∀ E ∈ H, E.card = s) (A : Finset V) (hA : A ∈ H)
    (hdis : ((H.erase A : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id) :
    1 - Real.exp (-1) ≤ Wt s H := by
  classical
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  set L := H.erase A with hLdef
  have hL : ∀ B ∈ L, B.card = s := fun B hB => hu B (mem_of_mem_erase hB)
  have h := leaf_induction s hs ∅ (by simp) L hL hdis (by simp) A
  have hH : L ∪ insert A ∅ = H := by
    rw [hLdef]
    ext E
    simp only [mem_union, mem_erase, mem_insert, notMem_empty, or_false]
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact h
      · rw [h]; exact hA
    · intro hE
      by_cases hEA : E = A
      · exact Or.inr hEA
      · exact Or.inl ⟨hEA, hE⟩
  have hins : (insert (A \ L.biUnion id) ∅ : Finset (Finset V)) = {A \ L.biUnion id} := rfl
  rw [hH, empty_weight s hs, hins, single_weight_card] at h
  have hcard : ((A \ L.biUnion id).card : ℝ) = s - ∑ B ∈ L, ((A ∩ B).card : ℝ) := by
    have h1 : (A \ L.biUnion id).card + (A ∩ L.biUnion id).card = A.card :=
      Finset.card_sdiff_add_card_inter A _
    have h2 : A ∩ L.biUnion id = L.biUnion (fun B => A ∩ B) := by
      rw [Finset.inter_biUnion]; rfl
    have h3 : (L.biUnion (fun B => A ∩ B)).card = ∑ B ∈ L, (A ∩ B).card := by
      apply Finset.card_biUnion
      intro B hB C hC hBC
      exact (hdis hB hC hBC).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [h2, h3, hu A hA] at h1
    have h4 : ((A \ L.biUnion id).card : ℝ) + ((∑ B ∈ L, (A ∩ B).card : ℕ) : ℝ) = s := by
      exact_mod_cast h1
    push_cast at h4
    linarith
  set z : ℝ := ∑ B ∈ L, ((A ∩ B).card : ℝ) / s with hz
  have hz0 : 0 ≤ z := Finset.sum_nonneg (fun B _ => by positivity)
  have hv : ((A \ L.biUnion id).card : ℝ) / s = 1 - z := by
    rw [hcard, sub_div, div_self hs0.ne', hz, Finset.sum_div]
  have hfac : ∀ B ∈ L, (0:ℝ) ≤ 1 - ((A ∩ B).card : ℝ) / s := by
    intro B hB
    rw [sub_nonneg, div_le_one hs0]
    have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))).trans (hL B hB).le
    exact_mod_cast this
  have hP : ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) ≤ Real.exp (-z) := by
    have : Real.exp (-z) = ∏ B ∈ L, Real.exp (-(((A ∩ B).card : ℝ) / s)) := by
      rw [← Real.exp_sum, hz, Finset.sum_neg_distrib]
    rw [this]
    exact Finset.prod_le_prod hfac (fun B _ => Real.one_sub_le_exp_neg _)
  have hze : z * Real.exp (-z) ≤ Real.exp (-1) := by
    have h1 := Real.add_one_le_exp (z - 1)
    have h2 : Real.exp (z - 1) * Real.exp (-z) = Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (-z)]
  rw [hv] at h
  nlinarith [mul_le_mul_of_nonneg_left hP hz0]

theorem profile_row_sum {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (row : ι → Finset W) (i : ι) :
    ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => i ∈ S),
      (univ.filter (fun c : W => univ.filter (fun j => c ∈ row j) = S)).card = (row i).card := by
  classical
  have h2 := Finset.card_eq_sum_card_fiberwise (s := row i)
    (t := univ.filter (fun S : Finset ι => i ∈ S))
    (f := fun c => univ.filter (fun j => c ∈ row j)) (by
      intro c hc
      exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hc⟩⟩)
  rw [h2]
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have hi := (mem_filter.1 hS).2
    rw [← h] at hi
    exact (mem_filter.1 hi).2
  · exact fun h => h.2

def triF : ℕ → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {0, 1}
  | 4 => {0, 2}
  | _ => {1, 2}

theorem triangle_poly (a b c X Y Z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (r0 : a + X + Y = 1) (r1 : b + X + Z = 1) (r2 : c + Y + Z = 1) :
    (11:ℝ)/16 ≤ X*Y + X*Z + Y*Z + X*c + Y*b + Z*a + a*b*c := by
  have hX' : X = (1 - a - b + c) / 2 := by linarith
  have hY' : Y = (1 - a + b - c) / 2 := by linarith
  have hZ' : Z = (1 + a - b - c) / 2 := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hid : 4 * (X*Y + X*Z + Y*Z + X*c + Y*b + Z*a + a*b*c) =
      3 + (c - a - b + 2*a*b)^2 - 4*(a*(1-a))*(b*(1-b)) := by
    rw [hX', hY', hZ']; ring
  have h1 : a*(1-a) ≤ 1/4 := by nlinarith [sq_nonneg (a - 1/2)]
  have h2 : b*(1-b) ≤ 1/4 := by nlinarith [sq_nonneg (b - 1/2)]
  have h3 : 0 ≤ a*(1-a) := mul_nonneg ha (by linarith)
  have h4 : 0 ≤ b*(1-b) := mul_nonneg hb (by linarith)
  have h5 : (a*(1-a))*(b*(1-b)) ≤ 1/16 := by nlinarith
  nlinarith [sq_nonneg (c - a - b + 2*a*b)]

theorem triangle_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (T1 T2 T3 : Finset V) (h1 : T1.card = s) (h2 : T2.card = s) (h3 : T3.card = s)
    (hcom : T1 ∩ T2 ∩ T3 = ∅) : (11:ℝ)/16 ≤ Wt s {T1, T2, T3} := by
  classical
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  set row : Fin 3 → Finset V := ![T1, T2, T3] with hrow
  have himg : univ.image row = {T1, T2, T3} := by
    ext E
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Fin.exists_fin_succ,
      hrow]
    simp [eq_comm]
  rw [← himg, bridge s row]
  have hx0 : ∀ S : Finset (Fin 3), (0:ℝ) ≤
      ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s :=
    fun S => by positivity
  have hcert := TransversalMoments.certificate_le_psi (univ : Finset (Fin 3)) _ hx0 triF
    (fun p => ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) = triF p)).card : ℝ) / s)
    [[3,4],[3,5],[4,5],[3,2],[4,1],[5,0],[0,1,2]] (by decide) (by decide) (fun _ _ _ _ => rfl)
  refine le_trans ?_ hcert
  have rowsum : ∀ i : Fin 3, (row i).card = s := by
    intro i; fin_cases i <;> simp [hrow, h1, h2, h3]
  have e0 : (univ.filter (fun S : Finset (Fin 3) => (0 : Fin 3) ∈ S)) =
      {{0}, {0,1}, {0,2}, {0,1,2}} := by decide
  have e1 : (univ.filter (fun S : Finset (Fin 3) => (1 : Fin 3) ∈ S)) =
      {{1}, {0,1}, {1,2}, {0,1,2}} := by decide
  have e2 : (univ.filter (fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S)) =
      {{2}, {0,2}, {1,2}, {0,1,2}} := by decide
  have hfull : (univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({0,1,2} : Finset (Fin 3)))) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro c _ hc
    have m0 : (0 : Fin 3) ∈ univ.filter (fun i => c ∈ row i) := by rw [hc]; decide
    have m1 : (1 : Fin 3) ∈ univ.filter (fun i => c ∈ row i) := by rw [hc]; decide
    have m2 : (2 : Fin 3) ∈ univ.filter (fun i => c ∈ row i) := by rw [hc]; decide
    have hmem : c ∈ T1 ∩ T2 ∩ T3 := by
      simp only [mem_inter]
      exact ⟨⟨by simpa [hrow] using (mem_filter.1 m0).2, by simpa [hrow] using (mem_filter.1 m1).2⟩,
        by simpa [hrow] using (mem_filter.1 m2).2⟩
    rw [hcom] at hmem
    simp at hmem
  have r0 := profile_row_sum row 0
  have r1 := profile_row_sum row 1
  have r2 := profile_row_sum row 2
  rw [e0, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hfull, rowsum] at r0
  rw [e1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hfull, rowsum] at r1
  rw [e2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hfull, rowsum] at r2
  simp only [TransversalMoments.coverSum, triF, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
  set a : ℝ := ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({0} : Finset (Fin 3)))).card : ℝ) / s with ha
  set b : ℝ := ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({1} : Finset (Fin 3)))).card : ℝ) / s with hb
  set c : ℝ := ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({2} : Finset (Fin 3)))).card : ℝ) / s with hc
  set X : ℝ := ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({0,1} : Finset (Fin 3)))).card : ℝ) / s with hX
  set Y : ℝ := ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({0,2} : Finset (Fin 3)))).card : ℝ) / s with hY
  set Z : ℝ := ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
      ({1,2} : Finset (Fin 3)))).card : ℝ) / s with hZ
  have q0 : a + X + Y = 1 := by
    rw [ha, hX, hY, ← add_div, ← add_div, div_eq_one_iff_eq hs0.ne']
    have := r0; simp only [card_empty, add_zero] at this
    rw [← this]; push_cast; ring
  have q1 : b + X + Z = 1 := by
    rw [hb, hX, hZ, ← add_div, ← add_div, div_eq_one_iff_eq hs0.ne']
    have := r1; simp only [card_empty, add_zero] at this
    rw [← this]; push_cast; ring
  have q2 : c + Y + Z = 1 := by
    rw [hc, hY, hZ, ← add_div, ← add_div, div_eq_one_iff_eq hs0.ne']
    have := r2; simp only [card_empty, add_zero] at this
    rw [← this]; push_cast; ring
  have := triangle_poly a b c X Y Z (by rw [ha]; positivity) (by rw [hb]; positivity)
    (by rw [hX]; positivity) (by rw [hY]; positivity) (by rw [hZ]; positivity) q0 q1 q2
  linarith



theorem base_le : 1 - Real.exp (-1) ≤ (11:ℝ)/16 := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (-1)]

theorem deficit_le_one_main {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (H : Finset (Finset V)) (hu : ∀ E ∈ H, E.card = s)
    (hδ : H.card - finset_transversal_number H ≤ 1) :
    1 - Real.exp (-1) ≤ Wt s H := by
  classical
  have hne : ∀ E ∈ H, E.Nonempty := fun E hE => Finset.card_pos.1 (by rw [hu E hE]; exact hs)
  have keyb : ∀ G : Finset (Finset V), G ⊆ H → ∀ T : Finset V,
      (∀ E ∈ G, (T ∩ E).Nonempty) → G.card ≤ T.card + 1 := by
    intro G hGH T hT
    have h := hit_bound H G hne T hT
    have h3 := Finset.card_sdiff_of_subset hGH
    have h4 := Finset.card_le_card hGH
    omega
  -- no two vertex-disjoint intersecting pairs
  have M2 : ∀ e1 ∈ H, ∀ e2 ∈ H, ∀ e3 ∈ H, ∀ e4 ∈ H, e1 ≠ e2 → ¬ Disjoint e1 e2 → e3 ≠ e4 →
      ¬ Disjoint e3 e4 → e1 ≠ e3 → e1 ≠ e4 → e2 ≠ e3 → e2 ≠ e4 → False := by
    intro e1 m1 e2 m2 e3 m3 e4 m4 n12 d12 n34 d34 n13 n14 n23 n24
    obtain ⟨v1, hv1, hv1'⟩ := Finset.not_disjoint_iff.1 d12
    obtain ⟨v2, hv2, hv2'⟩ := Finset.not_disjoint_iff.1 d34
    have hc : ({e1, e2, e3, e4} : Finset (Finset V)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
    have hsub : ({e1, e2, e3, e4} : Finset (Finset V)) ⊆ H := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> rw [h] <;> assumption
    have hk := keyb _ hsub {v1, v2} (by
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with h | h | h | h <;> rw [h]
      · exact ⟨v1, Finset.mem_inter.2 ⟨by simp, hv1⟩⟩
      · exact ⟨v1, Finset.mem_inter.2 ⟨by simp, hv1'⟩⟩
      · exact ⟨v2, Finset.mem_inter.2 ⟨by simp, hv2⟩⟩
      · exact ⟨v2, Finset.mem_inter.2 ⟨by simp, hv2'⟩⟩)
    have hT2 : ({v1, v2} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  have hp1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  by_cases h0 : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ ¬ Disjoint a b
  swap
  · rw [disjoint_family_weight s hs H hu (by
      intro E hE F hF hEF
      show Disjoint E F
      by_contra h
      exact h0 ⟨E, hE, F, hF, hEF, h⟩)]
    exact hp1
  obtain ⟨a, ha, b, hb, hab, dab⟩ := h0
  by_cases hca : ∀ E ∈ H, ∀ F ∈ H, E ≠ a → F ≠ a → E ≠ F → Disjoint E F
  · apply star_bound s hs H hu a ha
    intro E hE F hF hEF
    rw [Finset.mem_coe, Finset.mem_erase] at hE hF
    exact hca E hE.2 F hF.2 hE.1 hF.1 hEF
  by_cases hcb : ∀ E ∈ H, ∀ F ∈ H, E ≠ b → F ≠ b → E ≠ F → Disjoint E F
  · apply star_bound s hs H hu b hb
    intro E hE F hF hEF
    rw [Finset.mem_coe, Finset.mem_erase] at hE hF
    exact hcb E hE.2 F hF.2 hE.1 hF.1 hEF
  push Not at hca hcb
  obtain ⟨E, hE, F, hF, Ea, Fa, hEF, dEF⟩ := hca
  obtain ⟨E', hE', F', hF', Eb, Fb, hEF', dEF'⟩ := hcb
  -- an intersecting pair avoiding a contains b: get x with b ∩ x ≠ ∅
  have hx : ∃ x ∈ H, x ≠ a ∧ x ≠ b ∧ ¬ Disjoint b x := by
    by_cases h1 : E = b
    · exact ⟨F, hF, Fa, fun h => hEF (h1.trans h.symm), by rw [← h1]; exact dEF⟩
    by_cases h2 : F = b
    · exact ⟨E, hE, Ea, h1, by rw [← h2]; exact fun h => dEF h.symm⟩
    exact absurd (M2 a ha b hb E hE F hF hab dab hEF dEF (Ne.symm Ea) (Ne.symm Fa)
      (Ne.symm h1) (Ne.symm h2)) id
  have hy : ∃ y ∈ H, y ≠ a ∧ y ≠ b ∧ ¬ Disjoint a y := by
    by_cases h1 : E' = a
    · exact ⟨F', hF', fun h => hEF' (h1.trans h.symm), Fb, by rw [← h1]; exact dEF'⟩
    by_cases h2 : F' = a
    · exact ⟨E', hE', h1, Eb, by rw [← h2]; exact fun h => dEF' h.symm⟩
    exact absurd (M2 a ha b hb E' hE' F' hF' hab dab hEF' dEF' (Ne.symm h1) (Ne.symm h2)
      (Ne.symm Eb) (Ne.symm Fb)) id
  obtain ⟨x, hxH, xa, xb, dbx⟩ := hx
  obtain ⟨y, hyH, ya, yb, day⟩ := hy
  have hxy : y = x := by
    by_contra hne
    exact M2 b hb x hxH a ha y hyH (Ne.symm xb) dbx (Ne.symm ya) day (Ne.symm hab) (Ne.symm yb)
      xa (Ne.symm hne)
  rw [hxy] at day
  -- everything else is isolated
  have hiso : ∀ B ∈ H \ ({a, b, x} : Finset (Finset V)), ∀ G ∈ H, G ≠ B → Disjoint B G := by
    intro B hB G hG hGB
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hB
    obtain ⟨hBH, Ba, Bb, Bx⟩ := hB
    by_contra hd
    by_cases g1 : G = a
    · rw [g1] at hd
      exact M2 B hBH a ha b hb x hxH Ba hd (Ne.symm xb) dbx Bb Bx hab (Ne.symm xa)
    by_cases g2 : G = b
    · rw [g2] at hd
      exact M2 B hBH b hb a ha x hxH Bb hd (Ne.symm xa) day Ba Bx (Ne.symm hab) (Ne.symm xb)
    by_cases g3 : G = x
    · rw [g3] at hd
      exact M2 B hBH x hxH a ha b hb Bx hd hab dab Ba Bb xa xb
    exact M2 B hBH G hG a ha b hb (Ne.symm hGB) hd hab dab Ba Bb g1 g2
  have hK : ({a, b, x} : Finset (Finset V)) ⊆ H := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> rw [h] <;> assumption
  have hcom : a ∩ b ∩ x = ∅ := by
    by_contra hcom
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hcom
    simp only [Finset.mem_inter] at hv
    have hc : ({a, b, x} : Finset (Finset V)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
    have hk := keyb _ hK {v} (by
      intro E hE
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with h | h | h <;> rw [h]
      · exact ⟨v, Finset.mem_inter.2 ⟨by simp, hv.1.1⟩⟩
      · exact ⟨v, Finset.mem_inter.2 ⟨by simp, hv.1.2⟩⟩
      · exact ⟨v, Finset.mem_inter.2 ⟨by simp, hv.2⟩⟩)
    rw [Finset.card_singleton] at hk
    omega
  have hW1 : Wt s H = Wt s {a, b, x} := by
    have h1 := uniform_transversal_weight_disjoint_union ({a, b, x} : Finset (Finset V))
      (H \ {a, b, x}) (by rw [Finset.union_sdiff_of_subset hK]; exact hne)
      (fun A hA B hB => (hiso B hB A (hK hA)
        (fun h => (Finset.mem_sdiff.1 hB).2 (h ▸ hA))).symm) s
    rw [Finset.union_sdiff_of_subset hK, disjoint_family_weight s hs (H \ {a, b, x})
      (fun B hB => hu B (mem_sdiff.1 hB).1) (by
        intro B hB C hC hBC
        rw [Finset.mem_coe] at hB hC
        exact hiso B hB C (mem_sdiff.1 hC).1 (Ne.symm hBC)), mul_one] at h1
    exact h1
  rw [hW1]
  exact base_le.trans (triangle_bound s hs a b x (hu a ha) (hu b hb) (hu x hxH) hcom)


end DeficitOneWeight

theorem uniform_transversal_weight_deficit_le_one
    {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (H : Finset (Finset V))
    (hu : ∀ E ∈ H, E.card = s)
    (hδ : H.card - finset_transversal_number H ≤ 1) :
    1 - Real.exp (-1) ≤ uniform_minimal_transversal_weight s H := by
  exact DeficitOneWeight.deficit_le_one_main s hs H hu hδ
