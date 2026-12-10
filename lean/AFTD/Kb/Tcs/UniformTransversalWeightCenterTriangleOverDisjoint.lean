import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.TriangleCenterSupportDeficitTwo
import AFTD.Kb.Tcs.TrianglePartialCenterWeight
import AFTD.Kb.Tcs.NormalizedTriangleSupportProfile
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.SupportMinimalCoverWeightSum
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.SingleLeafOneRepresentativeWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformTransversalWeightInjectiveRelabel
import AFTD.Kb.Tcs.UniformTransversalWeightDisjointUnion
import AFTD.Kb.Tcs.TransversalSupportMomentTableLowerBound
import AFTD.Kb.Tcs.SupportColorCoverIffFamilyTransversal
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Weight

/-!
# uniform_transversal_weight_center_triangle_over_disjoint

Topic: combinatorics   Node: 86f8b17067be

Provenance: helper lemma. arXiv:2612.00371v1, proof of Theorem 7.11, type T (identity (25) and the reduction to the triangle optimization), combined with the proved bound triangle_center_support_deficit_two.

Let s be a positive natural number and H a finite family of s-element subsets of a finite type V. Suppose A, T1, T2, T3 are four distinct members of H, no element lies in all of T1, T2, T3, the members of H other than these four are pairwise disjoint, and each of them is disjoint from T1, T2 and T3 (they may meet A). Then the minimal-transversal weight of H at normalization s is at least (1−exp(−1))². No deficit hypothesis is made.
-/

namespace CenterTriangleWeight
open Finset

local notation "Wt" => uniform_minimal_transversal_weight

open Classical in
set_option maxHeartbeats 1000000 in
theorem bridgeJ {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W] (s : ℕ)
    (row : ι → Finset W) (J : Finset ι) :
    uniform_minimal_transversal_weight s (J.image row) =
      TransversalMoments.psi J (fun S =>
        ((univ.filter (fun c : W => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s) := by
  classical
  let sppt : W → Finset ι := fun c => univ.filter (fun i => c ∈ row i)
  let valid : Finset ι → Finset W := fun S => univ.filter (fun c : W => sppt c = S)
  let f : W → Finset ι × W := fun c => (sppt c, c)
  have hf : Function.Injective f := fun a b h => congrArg Prod.snd h
  let A := J.image (fun j => (univ : Finset (Finset ι × W)).filter
    (fun c => c.2 ∈ valid c.1 ∧ j ∈ id c.1))
  have hA : (J.image row).image (fun E => E.image f) = A := by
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
      (∀ E ∈ A, (X ∩ E).Nonempty) ↔ ts1521_color_cover J id valid X :=
    (support_color_cover_iff_family_transversal J id valid X).symm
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


theorem center_marking {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (F0 : Finset (Finset V)) (X P : Finset V) (hPX : P ⊆ X) (hPF : ∀ E ∈ F0, Disjoint E P) :
    Wt s F0 + (1 - 1 / (s:ℝ)) ^ P.card * (Wt s (insert (X \ P) F0) - Wt s F0) ≤
      Wt s (insert X F0) := by
  classical
  have h := uniform_transversal_independent_marking_domination s hs (insert X F0) P
  have hsd : ∀ E ∈ F0, E \ P = E := fun E hE => Finset.sdiff_eq_self_iff_disjoint.2 (hPF E hE)
  have hval : ∀ Q ∈ P.powerset, TransversalLeaf.value s (insert X F0) P Q =
      Wt s F0 + (if Q = ∅ then (Wt s (insert (X \ P) F0) - Wt s F0) else 0) := by
    intro Q hQ
    rw [Finset.mem_powerset] at hQ
    unfold TransversalLeaf.value
    by_cases hQe : Q = ∅
    · rw [if_pos hQe, add_sub_cancel]
      congr 1
      ext E
      unfold TransversalLeaf.residual
      simp only [mem_image, mem_filter, mem_insert, hQe, disjoint_empty_right, and_true]
      constructor
      · rintro ⟨E0, h | h, rfl⟩
        · rw [h]; exact Or.inl rfl
        · rw [hsd E0 h]; exact Or.inr h
      · rintro (h | h)
        · exact ⟨X, Or.inl rfl, h.symm⟩
        · exact ⟨E, Or.inr h, hsd E h⟩
    · rw [if_neg hQe, add_zero]
      congr 1
      ext E
      unfold TransversalLeaf.residual
      simp only [mem_image, mem_filter, mem_insert]
      constructor
      · rintro ⟨E0, ⟨h | h, hd⟩, rfl⟩
        · exfalso
          rw [h] at hd
          obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hQe
          exact Finset.disjoint_left.1 hd (hPX (hQ hc)) hc
        · rw [hsd E0 h]; exact h
      · intro h
        exact ⟨E, ⟨Or.inr h, (hPF E h).mono_right hQ⟩, hsd E h⟩
  unfold TransversalBernoulli.avg at h
  rw [Finset.sum_congr rfl (fun Q hQ => by rw [hval Q hQ])] at h
  have e1 : ∑ Q ∈ P.powerset, (1 / (s:ℝ)) ^ Q.card * (1 - 1 / (s:ℝ)) ^ (P.card - Q.card) *
      (Wt s F0 + (if Q = ∅ then (Wt s (insert (X \ P) F0) - Wt s F0) else 0)) =
      Wt s F0 + (1 - 1 / (s:ℝ)) ^ P.card * (Wt s (insert (X \ P) F0) - Wt s F0) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow, Finset.sum_ite_eq',
      if_pos (Finset.empty_mem_powerset _)]
    simp
  rw [e1] at h
  exact h

theorem min_cover_meets {R : Type*} [DecidableEq R] (J : Finset R) (T : Finset (Finset R))
    (hc : ts1521_index_cover J id T) (hm : ∀ U ⊂ T, ¬ ts1521_index_cover J id U)
    (S : Finset R) (hS : S ∈ T) : (S ∩ J).Nonempty := by
  classical
  by_contra hne
  apply hm (T.erase S) (Finset.erase_ssubset hS)
  intro j hj
  obtain ⟨i, hi, hji⟩ := hc j hj
  refine ⟨i, mem_erase.2 ⟨?_, hi⟩, hji⟩
  intro hiS
  apply hne
  rw [hiS] at hji
  exact ⟨j, mem_inter.2 ⟨hji, hj⟩⟩

theorem fin4_not_class (S : Finset (Fin 4)) (hS : S.Nonempty)
    (hc : S ∉ TriangleMomentCertificate.classes) : TriangleMomentCertificate.triangle ⊆ S := by
  revert S; decide

theorem fin4_only_three (S : Finset (Fin 4)) (hS : S.Nonempty)
    (hc : S ∩ TriangleMomentCertificate.triangle = ∅) : S = {3} := by
  revert S; decide



theorem triangle_center_main {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s)
    (H : Finset (Finset V))
    (hu : ∀ E ∈ H, E.card = s) (A T1 T2 T3 : Finset V)
    (hA : A ∈ H) (h1 : T1 ∈ H) (h2 : T2 ∈ H) (h3 : T3 ∈ H)
    (hA1 : A ≠ T1) (hA2 : A ≠ T2) (hA3 : A ≠ T3) (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h23 : T2 ≠ T3)
    (hcommon : T1 ∩ T2 ∩ T3 = ∅)
    (hdis : ((H \ {A, T1, T2, T3} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id)
    (hleaf : ∀ B ∈ H \ {A, T1, T2, T3}, Disjoint B T1 ∧ Disjoint B T2 ∧ Disjoint B T3) :
    (1 - Real.exp (-1)) ^ 2 ≤ Wt s H := by
  classical
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨tri, htri⟩ : ∃ tri : Finset (Finset V), tri = {T1, T2, T3} := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : Finset (Finset V), L = H \ {A, T1, T2, T3} := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Finset V, U = T1 ∪ T2 ∪ T3 := ⟨_, rfl⟩
  rw [← hLdef] at hdis hleaf
  have hmemtri : ∀ E, E ∈ tri ↔ E = T1 ∨ E = T2 ∨ E = T3 := by
    intro E; rw [htri]; simp
  have hmemU : ∀ c, c ∈ U ↔ c ∈ T1 ∨ c ∈ T2 ∨ c ∈ T3 := by
    intro c; rw [hUdef]; simp
  have htriH : ∀ E ∈ tri, E ∈ H := by
    intro E hE
    rcases (hmemtri E).1 hE with h | h | h <;> rw [h] <;> assumption
  have htriU : ∀ E ∈ tri, E ⊆ U := by
    intro E hE c hc
    rw [hmemU]
    rcases (hmemtri E).1 hE with h | h | h <;> rw [h] at hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr hc)
  have hL : ∀ B ∈ L, B.card = s := fun B hB => hu B (by rw [hLdef] at hB; exact (mem_sdiff.1 hB).1)
  have hF0 : ∀ E ∈ tri, E.Nonempty :=
    fun E hE => Finset.card_pos.1 (by rw [hu E (htriH E hE)]; exact hs)
  have hcross : ∀ B ∈ L, ∀ E ∈ tri, Disjoint B E := by
    intro B hB E hE
    obtain ⟨d1, d2, d3⟩ := hleaf B hB
    rcases (hmemtri E).1 hE with h | h | h <;> rw [h] <;> assumption
  have hLU : ∀ B ∈ L, Disjoint B U := by
    intro B hB
    obtain ⟨d1, d2, d3⟩ := hleaf B hB
    rw [hUdef, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨d1, d2⟩, d3⟩
  have hHeq : L ∪ insert A tri = H := by
    ext E
    rw [hLdef, htri]
    simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro (⟨h, _⟩ | h | h | h | h)
      · exact h
      all_goals (rw [h]; assumption)
    · intro hE
      by_cases hin : E = A ∨ E = T1 ∨ E = T2 ∨ E = T3
      · exact Or.inr hin
      · exact Or.inl ⟨hE, hin⟩
  have hleafI := leaf_induction s hs tri hF0 L hL hdis hcross A
  rw [hHeq] at hleafI
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset V, A' = A \ L.biUnion id := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Finset V, P = A' \ U := ⟨_, rfl⟩
  rw [← hA'def] at hleafI
  have hmark := center_marking s hs tri A' P (by rw [hPdef]; exact Finset.sdiff_subset) (by
    intro E hE
    rw [Finset.disjoint_left]
    intro c hc hcP
    rw [hPdef] at hcP
    exact (mem_sdiff.1 hcP).2 (htriU E hE hc))
  have hA'' : A' \ P = A ∩ U := by
    ext c
    rw [hPdef, hA'def]
    simp only [mem_sdiff, mem_inter, mem_biUnion, id, not_and, not_not, not_exists]
    constructor
    · rintro ⟨⟨hcA, _⟩, h⟩
      exact ⟨hcA, h ⟨hcA, by assumption⟩⟩
    · rintro ⟨hcA, hcU⟩
      exact ⟨⟨hcA, fun B hB hcB => Finset.disjoint_left.1 (hLU B hB) hcB hcU⟩, fun _ => hcU⟩
  rw [hA''] at hmark
  have hv0w : Wt s (insert (A ∩ U) tri) ≤ Wt s tri := by
    apply TransversalLeaf.removed_rows s hs (Finset.subset_insert _ _)
    intro E hE
    rcases mem_insert.1 hE with h | h
    · rw [h]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hu A hA).le
    · exact (hu E (htriH E h)).le
  -- leaf product
  have hfac : ∀ B ∈ L, (0:ℝ) ≤ 1 - ((A ∩ B).card : ℝ) / s := by
    intro B hB
    rw [sub_nonneg, div_le_one hs0]
    have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))).trans (hL B hB).le
    exact_mod_cast this
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ∑ B ∈ L, ((A ∩ B).card : ℝ) / s := ⟨_, rfl⟩
  have hPi : ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) ≤ Real.exp (-z) := by
    have : Real.exp (-z) = ∏ B ∈ L, Real.exp (-(((A ∩ B).card : ℝ) / s)) := by
      rw [← Real.exp_sum, hz, Finset.sum_neg_distrib]
    rw [this]
    exact Finset.prod_le_prod hfac (fun B _ => Real.one_sub_le_exp_neg _)
  have hPi0 : 0 ≤ ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) := Finset.prod_nonneg hfac
  have hq0 : (0:ℝ) ≤ 1 - 1 / (s:ℝ) := by
    rw [sub_nonneg, div_le_one hs0]
    exact_mod_cast hs
  have hq : (1 - 1 / (s:ℝ)) ^ P.card ≤ Real.exp (-((P.card : ℝ) / s)) := by
    have h1 : (1 - 1 / (s:ℝ)) ≤ Real.exp (-(1 / (s:ℝ))) := Real.one_sub_le_exp_neg _
    have h2 := pow_le_pow_left₀ hq0 h1 P.card
    rw [← Real.exp_nat_mul] at h2
    have h3 : (P.card : ℝ) * -(1 / (s:ℝ)) = -((P.card : ℝ) / s) := by ring
    rw [h3] at h2
    exact h2
  have hqn : (0:ℝ) ≤ (1 - 1 / (s:ℝ)) ^ P.card := pow_nonneg hq0 _
  -- the support profile of (T1, T2, T3, A)
  obtain ⟨row, hrow⟩ : ∃ row : Fin 4 → Finset V, row = ![T1, T2, T3, A] := ⟨_, rfl⟩
  have hr0 : row 0 = T1 := by rw [hrow]; rfl
  have hr1 : row 1 = T2 := by rw [hrow]; rfl
  have hr2 : row 2 = T3 := by rw [hrow]; rfl
  have hr3 : row 3 = A := by rw [hrow]; rfl
  have hrowcard : ∀ i, (row i).card = s := by
    intro i
    fin_cases i
    · show (row 0).card = s; rw [hr0]; exact hu T1 h1
    · show (row 1).card = s; rw [hr1]; exact hu T2 h2
    · show (row 2).card = s; rw [hr2]; exact hu T3 h3
    · show (row 3).card = s; rw [hr3]; exact hu A hA
  obtain ⟨xr, hxr⟩ : ∃ xr : Finset (Fin 4) → ℝ, xr = fun S =>
      ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) = S)).card : ℝ) / s := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset (Fin 4) → ℝ, x = fun S =>
      if S ∈ TriangleMomentCertificate.classes then xr S else 0 := ⟨_, rfl⟩
  have hxr0 : ∀ S, 0 ≤ xr S := fun S => by rw [hxr]; positivity
  -- supports containing the triangle carry no colour
  have hfull : ∀ S : Finset (Fin 4), TriangleMomentCertificate.triangle ⊆ S →
      univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) = S) = ∅ := by
    intro S hS
    apply Finset.filter_eq_empty_iff.2
    intro c _ hc
    have m0 : (0 : Fin 4) ∈ univ.filter (fun i => c ∈ row i) := by
      rw [hc]; exact hS (by decide)
    have m1 : (1 : Fin 4) ∈ univ.filter (fun i => c ∈ row i) := by
      rw [hc]; exact hS (by decide)
    have m2 : (2 : Fin 4) ∈ univ.filter (fun i => c ∈ row i) := by
      rw [hc]; exact hS (by decide)
    have hmem : c ∈ T1 ∩ T2 ∩ T3 := by
      simp only [mem_inter]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hr0]; exact (mem_filter.1 m0).2
      · rw [← hr1]; exact (mem_filter.1 m1).2
      · rw [← hr2]; exact (mem_filter.1 m2).2
    rw [hcommon] at hmem
    simp at hmem
  have hxrfull : ∀ S : Finset (Fin 4), S.Nonempty → S ∉ TriangleMomentCertificate.classes →
      xr S = 0 := by
    intro S hS hc
    rw [hxr]
    simp only [hfull S (fin4_not_class S hS hc), card_empty, Nat.cast_zero, zero_div]
  have hnorm : normalized_triangle_support_profile x := by
    refine ⟨?_, ?_⟩
    · intro S
      rw [hx]
      by_cases hS : S ∈ TriangleMomentCertificate.classes
      · simp only [if_pos hS]
        refine ⟨hxr0 S, ?_⟩
        have hSne : S.Nonempty := by
          simp only [TriangleMomentCertificate.classes, mem_filter, mem_univ, true_and] at hS
          exact hS.1
        obtain ⟨i, hi⟩ := hSne
        have hsub : univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) = S) ⊆ row i := by
          intro c hc
          have h1 := (mem_filter.1 hc).2
          rw [← h1] at hi
          exact (mem_filter.1 hi).2
        have h2 := Finset.card_le_card hsub
        rw [hrowcard i] at h2
        rw [hxr]
        simp only
        rw [div_le_one hs0]
        exact_mod_cast h2
      · simp only [if_neg hS]
        exact ⟨le_refl _, zero_le_one⟩
    · intro i
      have e1 : ∑ S ∈ TriangleMomentCertificate.classes.filter (fun S => i ∈ S), x S =
          ∑ S ∈ TriangleMomentCertificate.classes.filter (fun S => i ∈ S), xr S := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [hx]
        simp only [if_pos (mem_filter.1 hS).1]
      have e2 : ∑ S ∈ TriangleMomentCertificate.classes.filter (fun S => i ∈ S), xr S =
          ∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S => i ∈ S), xr S := by
        apply Finset.sum_subset
        · intro S hS
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2⟩
        · intro S hS hS'
          have hi := (mem_filter.1 hS).2
          apply hxrfull S ⟨i, hi⟩
          intro hc
          exact hS' (mem_filter.2 ⟨hc, hi⟩)
      rw [e1, e2, hxr]
      simp only
      rw [← Finset.sum_div, div_eq_one_iff_eq hs0.ne']
      have := profile_row_sum row i
      rw [hrowcard i] at this
      exact_mod_cast this
  have hT := triangle_center_support_deficit_two x hnorm
  unfold triangle_partial_center_weight at hT
  simp only at hT
  -- identify the triangle weight
  have hw : TransversalMoments.psi TriangleMomentCertificate.triangle
      (fun S => if S ∈ TriangleMomentCertificate.actual then x S else 0) = Wt s tri := by
    have himg : TriangleMomentCertificate.triangle.image row = tri := by
      rw [htri]
      ext E
      simp only [TriangleMomentCertificate.triangle, mem_image, mem_insert, mem_singleton,
        exists_eq_or_imp, exists_eq_left, hr0, hr1, hr2]
      simp [eq_comm]
    rw [← himg, bridgeJ s row]
    unfold TransversalMoments.psi
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.prod_congr rfl
    intro S hS
    have hT' := (mem_filter.1 hT).2
    have hmeet := min_cover_meets _ T hT'.1 hT'.2 S hS
    have hSne : S.Nonempty := hmeet.mono Finset.inter_subset_left
    have hS3 : S ≠ {3} := by
      intro h
      rw [h] at hmeet
      revert hmeet
      decide
    beta_reduce
    by_cases hc : S ∈ TriangleMomentCertificate.classes
    · have ha : S ∈ TriangleMomentCertificate.actual := mem_erase.2 ⟨hS3, hc⟩
      rw [if_pos ha, hx]
      simp only [if_pos hc]
      rw [hxr]
    · have ha : S ∉ TriangleMomentCertificate.actual := fun h => hc (mem_of_mem_erase h)
      rw [if_neg ha]
      have := hxrfull S hSne hc
      rw [hxr] at this
      exact this.symm
  have hrowkey : ∀ (r : Fin 4 → Finset V) (c : V),
      univ.filter (fun i => c ∈ r i) = ({3} : Finset (Fin 4)) →
      c ∈ r 3 ∧ ∀ k : Fin 4, k ≠ 3 → c ∉ r k := by
    intro r c hc
    refine ⟨?_, ?_⟩
    · have m3 : (3 : Fin 4) ∈ univ.filter (fun i => c ∈ r i) := by rw [hc]; simp
      exact (mem_filter.1 m3).2
    · intro k hk hck
      have : k ∈ univ.filter (fun i => c ∈ r i) := mem_filter.2 ⟨mem_univ _, hck⟩
      rw [hc, mem_singleton] at this
      exact hk this
  have hv : TransversalMoments.psi (univ : Finset (Fin 4))
      (fun S => if S ∈ TriangleMomentCertificate.actual then x S else 0) =
      Wt s (insert (A ∩ U) tri) := by
    obtain ⟨row2, hrow2⟩ : ∃ row2 : Fin 4 → Finset V, row2 = ![T1, T2, T3, A ∩ U] := ⟨_, rfl⟩
    have q0 : row2 0 = T1 := by rw [hrow2]; rfl
    have q1 : row2 1 = T2 := by rw [hrow2]; rfl
    have q2 : row2 2 = T3 := by rw [hrow2]; rfl
    have q3 : row2 3 = A ∩ U := by rw [hrow2]; rfl
    have himg : (univ : Finset (Fin 4)).image row2 = insert (A ∩ U) tri := by
      rw [htri]
      ext E
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · have h : row2 0 = E := hi
          rw [q0] at h; exact Or.inr (Or.inl h.symm)
        · have h : row2 1 = E := hi
          rw [q1] at h; exact Or.inr (Or.inr (Or.inl h.symm))
        · have h : row2 2 = E := hi
          rw [q2] at h; exact Or.inr (Or.inr (Or.inr h.symm))
        · have h : row2 3 = E := hi
          rw [q3] at h; exact Or.inl h.symm
      · rintro (h | h | h | h)
        · exact ⟨3, by rw [q3, h]⟩
        · exact ⟨0, by rw [q0, h]⟩
        · exact ⟨1, by rw [q1, h]⟩
        · exact ⟨2, by rw [q2, h]⟩
    rw [← himg, bridgeJ s row2]
    unfold TransversalMoments.psi
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.prod_congr rfl
    intro S hS
    beta_reduce
    have hT' := (mem_filter.1 hT).2
    have hSne : S.Nonempty :=
      (min_cover_meets _ T hT'.1 hT'.2 S hS).mono Finset.inter_subset_left
    have hsup : ∀ c, c ∈ U →
        univ.filter (fun i => c ∈ row2 i) = univ.filter (fun i => c ∈ row i) := by
      intro c hcU
      apply Finset.filter_congr
      intro i _
      fin_cases i
      · show c ∈ row2 0 ↔ c ∈ row 0
        rw [q0, hr0]
      · show c ∈ row2 1 ↔ c ∈ row 1
        rw [q1, hr1]
      · show c ∈ row2 2 ↔ c ∈ row 2
        rw [q2, hr2]
      · show c ∈ row2 3 ↔ c ∈ row 3
        rw [q3, hr3, mem_inter]
        exact ⟨fun h => h.1, fun h => ⟨h, hcU⟩⟩
    have hinU : ∀ (c : V) (i : Fin 4), i ∈ TriangleMomentCertificate.triangle →
        (c ∈ row i ∨ c ∈ row2 i) → c ∈ U := by
      intro c i hi h
      rw [hmemU]
      simp only [TriangleMomentCertificate.triangle, mem_insert, mem_singleton] at hi
      rcases hi with hi | hi | hi <;> rw [hi] at h
      · rw [hr0, q0] at h; exact Or.inl (h.elim id id)
      · rw [hr1, q1] at h; exact Or.inr (Or.inl (h.elim id id))
      · rw [hr2, q2] at h; exact Or.inr (Or.inr (h.elim id id))
    by_cases hmeet : (S ∩ TriangleMomentCertificate.triangle).Nonempty
    · have hvalid : univ.filter (fun c : V => univ.filter (fun i => c ∈ row2 i) = S) =
          univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) = S) := by
        obtain ⟨i, hi⟩ := hmeet
        rw [mem_inter] at hi
        ext c
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h
          have hci : c ∈ row2 i := by
            have := hi.1; rw [← h] at this; exact (mem_filter.1 this).2
          rw [← hsup c (hinU c i hi.2 (Or.inr hci))]; exact h
        · intro h
          have hci : c ∈ row i := by
            have := hi.1; rw [← h] at this; exact (mem_filter.1 this).2
          rw [hsup c (hinU c i hi.2 (Or.inl hci))]; exact h
      rw [hvalid]
      have hS3 : S ≠ {3} := by
        intro h
        rw [h] at hmeet
        revert hmeet
        decide
      by_cases hc : S ∈ TriangleMomentCertificate.classes
      · have ha : S ∈ TriangleMomentCertificate.actual := mem_erase.2 ⟨hS3, hc⟩
        rw [if_pos ha, hx]
        simp only [if_pos hc]
        rw [hxr]
      · have ha : S ∉ TriangleMomentCertificate.actual := fun h => hc (mem_of_mem_erase h)
        rw [if_neg ha]
        have := hxrfull S hSne hc
        rw [hxr] at this
        exact this.symm
    · have hS3 : S = {3} :=
        fin4_only_three S hSne (Finset.not_nonempty_iff_eq_empty.1 hmeet)
      rw [hS3, if_neg (show ({3} : Finset (Fin 4)) ∉ TriangleMomentCertificate.actual by decide)]
      have hemp : univ.filter (fun c : V => univ.filter (fun i => c ∈ row2 i) =
          ({3} : Finset (Fin 4))) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro c _ hc
        obtain ⟨m3, key⟩ := hrowkey row2 c hc
        rw [q3] at m3
        have hcU := (mem_inter.1 m3).2
        rw [hmemU] at hcU
        rcases hcU with h | h | h
        · exact key 0 (by decide) (by rw [q0]; exact h)
        · exact key 1 (by decide) (by rw [q1]; exact h)
        · exact key 2 (by decide) (by rw [q2]; exact h)
      rw [hemp]
      simp
  have hx3 : x {3} ≤ (P.card : ℝ) / s + z := by
    rw [hx]
    simp only [if_pos (show ({3} : Finset (Fin 4)) ∈ TriangleMomentCertificate.classes by decide)]
    rw [hxr]
    simp only
    have hsub : univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
        ({3} : Finset (Fin 4))) ⊆ P ∪ L.biUnion (fun B => A ∩ B) := by
      intro c hc
      obtain ⟨m3, key⟩ := hrowkey row c (mem_filter.1 hc).2
      rw [hr3] at m3
      have hcU : c ∉ U := by
        rw [hmemU]
        rintro (h | h | h)
        · exact key 0 (by decide) (by rw [hr0]; exact h)
        · exact key 1 (by decide) (by rw [hr1]; exact h)
        · exact key 2 (by decide) (by rw [hr2]; exact h)
      by_cases hcL : c ∈ L.biUnion id
      · obtain ⟨B, hB, hcB⟩ := mem_biUnion.1 hcL
        exact mem_union_right _ (mem_biUnion.2 ⟨B, hB, mem_inter.2 ⟨m3, hcB⟩⟩)
      · apply mem_union_left
        rw [hPdef, hA'def]
        exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨m3, hcL⟩, hcU⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (L.biUnion (fun B => A ∩ B)).card ≤ ∑ B ∈ L, (A ∩ B).card := Finset.card_biUnion_le
    have h3 : ((univ.filter (fun c : V => univ.filter (fun i => c ∈ row i) =
        ({3} : Finset (Fin 4)))).card : ℝ) ≤ (P.card : ℝ) + ∑ B ∈ L, ((A ∩ B).card : ℝ) := by
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    rw [hz, ← Finset.sum_div, ← add_div]
    exact div_le_div_of_nonneg_right h3 hs0.le
  rw [hw, hv] at hT
  have hexp : Real.exp (-((P.card : ℝ) / s)) * Real.exp (-z) ≤ Real.exp (-x {3}) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hd : Wt s (insert (A ∩ U) tri) - Wt s tri ≤ 0 := by linarith
  have hqP : (1 - 1 / (s:ℝ)) ^ P.card * ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) ≤
      Real.exp (-((P.card : ℝ) / s)) * Real.exp (-z) :=
    mul_le_mul hq hPi hPi0 (Real.exp_pos _).le
  have c1 : (Wt s (insert (A ∩ U) tri) - Wt s tri) * Real.exp (-x {3}) ≤
      (Wt s (insert (A ∩ U) tri) - Wt s tri) *
        ((1 - 1 / (s:ℝ)) ^ P.card * ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s)) :=
    mul_le_mul_of_nonpos_left (hqP.trans hexp) hd
  have c2 : ((1 - 1 / (s:ℝ)) ^ P.card * (Wt s (insert (A ∩ U) tri) - Wt s tri)) *
      ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) ≤
      (Wt s (insert A' tri) - Wt s tri) * ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) :=
    mul_le_mul_of_nonneg_right (by linarith) hPi0
  have e : (Wt s (insert (A ∩ U) tri) - Wt s tri) *
        ((1 - 1 / (s:ℝ)) ^ P.card * ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s)) =
      ((1 - 1 / (s:ℝ)) ^ P.card * (Wt s (insert (A ∩ U) tri) - Wt s tri)) *
      ∏ B ∈ L, (1 - ((A ∩ B).card : ℝ) / s) := by ring
  linarith


end CenterTriangleWeight

theorem uniform_transversal_weight_center_triangle_over_disjoint
    {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (H : Finset (Finset V))
    (hu : ∀ E ∈ H, E.card = s) (A T1 T2 T3 : Finset V)
    (hA : A ∈ H) (h1 : T1 ∈ H) (h2 : T2 ∈ H) (h3 : T3 ∈ H)
    (hA1 : A ≠ T1) (hA2 : A ≠ T2) (hA3 : A ≠ T3) (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h23 : T2 ≠ T3)
    (hcommon : T1 ∩ T2 ∩ T3 = ∅)
    (hdis : ((H \ {A, T1, T2, T3} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id)
    (hleaf : ∀ B ∈ H \ {A, T1, T2, T3}, Disjoint B T1 ∧ Disjoint B T2 ∧ Disjoint B T3) :
    (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H := by
  exact CenterTriangleWeight.triangle_center_main s hs H hu A T1 T2 T3 hA h1 h2 h3 hA1 hA2 hA3 h12 h13 h23 hcommon hdis hleaf
