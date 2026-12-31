import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PbIsPartition
import AFTD.Kb.GameTheoryEconomics.PbIsEfx
import AFTD.Kb.GameTheoryEconomics.PbIsParetoOptimal
import AFTD.Kb.GameTheoryEconomics.PbIsPriceCertificate
import AFTD.Kb.GameTheoryEconomics.PbAuxValGeOfValGe
import AFTD.Kb.GameTheoryEconomics.PbAuxValGtOfValGt
import AFTD.Kb.GameTheoryEconomics.PbLowCount
import AFTD.Kb.GameTheoryEconomics.PbBundleVal
import AFTD.Kb.GameTheoryEconomics.PbAuxVal
import AFTD.Kb.GameTheoryEconomics.PbHighCount

/-!
# pb_price_certificate_efx_po

Topic: fair_division   Node: 70a1a2caf077

Provenance: formalization of a published result. Source: arXiv:2612.48002 Proposition 3

Proposition 3: For n agents Fin n and a finite goods type G with decidable equality, let v : Fin n → G → ℝ be a personalized bivalued valuation profile taking values in {1, r i} with r i > 1 for all agents i, and let X : Fin n → Finset G be a partition allocation of G (pb_is_partition X). If there exist prices p : Fin n → ℝ and a level z : ℝ such that pb_is_price_certificate v r X p z holds, then X is both envy-free up to any good (pb_is_efx v X) and Pareto optimal (pb_is_pareto_optimal v X).
-/

lemma pb_price_certificate_efx_po_sum_partition_le
    {n : ℕ} {G : Type*} [DecidableEq G] [Fintype G]
    (X Y : Fin n → Finset G) (hX : pb_is_partition X) (hY : pb_is_partition Y)
    (f : Fin n → G → ℝ)
    (hf : ∀ k, ∀ g ∈ X k, ∀ i, f i g ≤ f k g) :
    ∑ i : Fin n, ∑ g ∈ Y i, f i g ≤ ∑ k : Fin n, ∑ g ∈ X k, f k g := by
  have hY_sum : ∑ i : Fin n, ∑ g ∈ Y i, f i g = ∑ g : G, ∑ i : Fin n, if g ∈ Y i then f i g else 0 := by
    rw [Finset.sum_comm]
    congr 1
    ext i
    rw [← Finset.sum_filter]
    congr 1
    ext g
    simp
  have hX_sum : ∑ k : Fin n, ∑ g ∈ X k, f k g = ∑ g : G, ∑ k : Fin n, if g ∈ X k then f k g else 0 := by
    rw [Finset.sum_comm]
    congr 1
    ext k
    rw [← Finset.sum_filter]
    congr 1
    ext g
    simp
  rw [hY_sum, hX_sum]
  apply Finset.sum_le_sum
  intro g _
  have hgY : g ∈ (Finset.univ : Finset G) := Finset.mem_univ g
  rw [← hY.2] at hgY
  rcases Finset.mem_biUnion.mp hgY with ⟨i0, _, hgi0⟩
  have hgX : g ∈ (Finset.univ : Finset G) := Finset.mem_univ g
  rw [← hX.2] at hgX
  rcases Finset.mem_biUnion.mp hgX with ⟨k0, _, hgk0⟩
  have hY_val : (∑ i : Fin n, if g ∈ Y i then f i g else 0) = f i0 g := by
    rw [Finset.sum_eq_single i0]
    · simp [hgi0]
    · intro i _ hi
      have hdisj := hY.1 i i0 hi
      have : g ∉ Y i := fun h => (Finset.disjoint_iff_ne.mp hdisj) g h g hgi0 rfl
      simp [this]
    · intro hi; exact False.elim (hi (Finset.mem_univ i0))
  have hX_val : (∑ k : Fin n, if g ∈ X k then f k g else 0) = f k0 g := by
    rw [Finset.sum_eq_single k0]
    · simp [hgk0]
    · intro k _ hk
      have hdisj := hX.1 k k0 hk
      have : g ∉ X k := fun h => (Finset.disjoint_iff_ne.mp hdisj) g h g hgk0 rfl
      simp [this]
    · intro hk; exact False.elim (hk (Finset.mem_univ k0))
  rw [hY_val, hX_val]
  exact hf k0 g hgk0 i0

lemma pb_price_certificate_efx_po_aux_val_sub_good_le_z
    {n : ℕ} {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (X : Fin n → Finset G)
    (p : Fin n → ℝ) (z : ℝ)
    (hp1 : ∀ i, 1 ≤ p i)
    (h6 : ∀ i, ((pb_high_count v r X i : ℝ) - 1) * p i ≤ z)
    (h7 : ∀ i, 0 < pb_low_count v r X i → (pb_high_count v r X i : ℝ) * p i + (pb_low_count v r X i : ℝ) - 1 ≤ z)
    (j : Fin n) (g0 : G) (hg0 : g0 ∈ X j) :
    pb_bundle_val (pb_aux_val v r p j) (X j \ {g0}) ≤ z := by
  rw [pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp]
  by_cases hvg : v j g0 = r j
  · have hhigh : {g ∈ X j \ {g0} | v j g = r j} = {g ∈ X j | v j g = r j} \ {g0} := by
      ext g; simp [and_assoc]; tauto
    have hlow : {g ∈ X j \ {g0} | v j g ≠ r j} = {g ∈ X j | v j g ≠ r j} := by
      ext g; simp; intro h; aesop
    rw [hhigh, hlow]
    have hg0_in_high : g0 ∈ {g ∈ X j | v j g = r j} := by simp [hg0, hvg]
    have hsub : {g0} ⊆ {g ∈ X j | v j g = r j} := Finset.singleton_subset_iff.mpr hg0_in_high
    have hcard_high : (({g ∈ X j | v j g = r j} \ {g0}).card : ℝ) =
        ({g ∈ X j | v j g = r j}.card : ℝ) - 1 := by
      rw [Finset.cast_card_sdiff hsub]; simp
    rw [hcard_high]
    change ((pb_high_count v r X j : ℝ) - 1) * p j + (pb_low_count v r X j : ℝ) ≤ z
    set q := (pb_high_count v r X j : ℝ)
    set e := (pb_low_count v r X j : ℝ)
    by_cases he0 : pb_low_count v r X j = 0
    · have he_zero : e = 0 := by simp [e, he0]
      rw [he_zero, add_zero]
      exact h6 j
    · have he_pos : 0 < pb_low_count v r X j := Nat.pos_of_ne_zero he0
      have h7j := h7 j he_pos
      have hp1j := hp1 j
      nlinarith
  · have hhigh : {g ∈ X j \ {g0} | v j g = r j} = {g ∈ X j | v j g = r j} := by
      ext g; simp; intro h; aesop
    have hlow : {g ∈ X j \ {g0} | v j g ≠ r j} = {g ∈ X j | v j g ≠ r j} \ {g0} := by
      ext g; simp [and_assoc]; tauto
    rw [hhigh, hlow]
    have hg0_in_low : g0 ∈ {g ∈ X j | v j g ≠ r j} := by simp [hg0, hvg]
    have hsub : {g0} ⊆ {g ∈ X j | v j g ≠ r j} := Finset.singleton_subset_iff.mpr hg0_in_low
    have hcard_low : (({g ∈ X j | v j g ≠ r j} \ {g0}).card : ℝ) =
        ({g ∈ X j | v j g ≠ r j}.card : ℝ) - 1 := by
      rw [Finset.cast_card_sdiff hsub]; simp
    rw [hcard_low]
    change (pb_high_count v r X j : ℝ) * p j + ((pb_low_count v r X j : ℝ) - 1) ≤ z
    have he_pos : 0 < pb_low_count v r X j := by
      dsimp [pb_low_count]
      exact Finset.card_pos.mpr ⟨g0, hg0_in_low⟩
    have h7j := h7 j he_pos
    linarith

open Classical in
/-- Proposition 3 (PR-3649): Every allocation admitting a price certificate is EFX and Pareto optimal. -/
theorem pb_price_certificate_efx_po
    (n : ℕ) {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (hr : ∀ i, 1 < r i)
    (hv : ∀ i g, v i g = 1 ∨ v i g = r i)
    (X : Fin n → Finset G) (hX : pb_is_partition X)
    (hcert : ∃ p z, pb_is_price_certificate v r X p z) :
    pb_is_efx v X ∧ pb_is_pareto_optimal v X := by
  rcases hcert with ⟨p, z, hz, hp_bounds, h3, h2, h5, h6, h7⟩
  have hefx : pb_is_efx v X := by
    intro i j hij g0 hg0
    by_contra h_not_le
    have h_lt : pb_bundle_val (v i) (X i) < pb_bundle_val (v i) (X j \ {g0}) := lt_of_not_ge h_not_le
    have h_aux_gt := pb_aux_val_gt_of_val_gt n v r hr hv X p hp_bounds h2 i (X j \ {g0}) h_lt
    have h_le1 : pb_bundle_val (pb_aux_val v r p i) (X j \ {g0}) ≤ pb_bundle_val (pb_aux_val v r p j) (X j \ {g0}) := by
      dsimp [pb_bundle_val]
      apply Finset.sum_le_sum
      intro g hg
      have hg_in_Xj : g ∈ X j := (Finset.mem_sdiff.mp hg).1
      exact h3 j g hg_in_Xj i
    have h_le2 : pb_bundle_val (pb_aux_val v r p j) (X j \ {g0}) ≤ z :=
      pb_price_certificate_efx_po_aux_val_sub_good_le_z v r X p z (fun k => (hp_bounds k).1) h6 h7 j g0 hg0
    have h_le3 : z ≤ pb_bundle_val (pb_aux_val v r p i) (X i) := by
      rw [pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp]
      exact h5 i
    linarith
  have hpo : pb_is_pareto_optimal v X := by
    intro ⟨Y, hY, hY_le, ⟨i0, hi0_lt⟩⟩
    have h_aux_le : ∀ i, pb_bundle_val (pb_aux_val v r p i) (X i) ≤ pb_bundle_val (pb_aux_val v r p i) (Y i) :=
      fun i => pb_aux_val_ge_of_val_ge n v r hr hv X p hp_bounds h2 i (Y i) (hY_le i)
    have h_aux_lt : pb_bundle_val (pb_aux_val v r p i0) (X i0) < pb_bundle_val (pb_aux_val v r p i0) (Y i0) :=
      pb_aux_val_gt_of_val_gt n v r hr hv X p hp_bounds h2 i0 (Y i0) hi0_lt
    have h_sum_lt : ∑ i : Fin n, pb_bundle_val (pb_aux_val v r p i) (X i) <
        ∑ i : Fin n, pb_bundle_val (pb_aux_val v r p i) (Y i) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact h_aux_le i
      · exact ⟨i0, Finset.mem_univ i0, h_aux_lt⟩
    have h_part_le : ∑ i : Fin n, ∑ g ∈ Y i, pb_aux_val v r p i g ≤
        ∑ k : Fin n, ∑ g ∈ X k, pb_aux_val v r p k g :=
      pb_price_certificate_efx_po_sum_partition_le X Y hX hY (pb_aux_val v r p) (fun k g hg i => h3 k g hg i)
    dsimp [pb_bundle_val] at h_sum_lt
    linarith
  exact ⟨hefx, hpo⟩
