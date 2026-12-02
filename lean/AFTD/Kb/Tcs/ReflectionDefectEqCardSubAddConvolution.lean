import AFTD.Prelude

/-!
# reflection_defect_eq_card_sub_addConvolution

Topic: combinatorics   Node: 4f91b99709bf

Provenance: helper lemma. arXiv:2611.38615 Lemma 4.1, equation (5)

For every element a of a subset A of a subgroup H in a finite additive abelian group, with B = H \ A, the reflection defect |A \ (2a - A)| equals |B| - r_{B+B}(2a).
-/

open scoped Pointwise in
open Classical in
/-- Identity relating reflection defect to complement representation count: |A \ (2a - A)| = |B| - r_{B+B}(2a). -/
lemma reflection_defect_eq_card_sub_addConvolution
    {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (A : Finset G)
    (hA : (A : Set G) ⊆ H) (a : G) (ha : a ∈ A) :
    let B : Finset G := (H : Set G).toFinset \ A
    (A \ (2 • a +ᵥ -A)).card = B.card - B.addConvolution B (2 • a) := by
  intro B
  have mem_vadd_neg_iff : ∀ (s : Finset G) (x : G), x ∈ 2 • a +ᵥ -s ↔ 2 • a - x ∈ s := by
    intro s x
    rw [Finset.mem_vadd_finset]
    simp only [vadd_eq_add, Finset.mem_neg']
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : 2 • a - (2 • a + y) = -y := by abel
      rw [this]
      exact hy
    · intro h
      refine ⟨-(2 • a - x), ?_, ?_⟩
      · rw [neg_neg]
        exact h
      · abel
  have h2a : 2 • a ∈ H := by
    rw [two_nsmul]
    exact H.add_mem (hA ha) (hA ha)
  have hmemB : ∀ x ∈ H, x ∈ B ↔ x ∉ A := by
    intro x hx
    change x ∈ (H : Set G).toFinset \ A ↔ x ∉ A
    rw [Finset.mem_sdiff, Set.mem_toFinset]
    exact and_iff_right hx
  have hmemA : ∀ x ∈ H, x ∈ A ↔ x ∉ B := by
    intro x hx
    rw [hmemB x hx, not_not]
  have hB_sub : ∀ x ∈ B, x ∈ H := by
    intro x hx
    change x ∈ (H : Set G).toFinset \ A at hx
    rw [Finset.mem_sdiff, Set.mem_toFinset] at hx
    exact hx.1
  have hA_sub : ∀ x ∈ A, x ∈ H := fun x hx => hA (Finset.mem_coe.mpr hx)
  have h_card : (A \ (2 • a +ᵥ -A)).card = (B \ (2 • a +ᵥ -B)).card := by
    apply Finset.card_nbij' (fun x => 2 • a - x) (fun x => 2 • a - x)
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_vadd_neg_iff] at hx
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_vadd_neg_iff]
      have hxH : x ∈ H := hA_sub x hx.1
      have h2axH : 2 • a - x ∈ H := H.sub_mem h2a hxH
      refine ⟨?_, ?_⟩
      · rw [hmemB _ h2axH]
        exact hx.2
      · intro hB
        rw [sub_sub_cancel] at hB
        rw [hmemB x hxH] at hB
        exact hB hx.1
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_vadd_neg_iff] at hx
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_vadd_neg_iff]
      have hxH : x ∈ H := hB_sub x hx.1
      have h2axH : 2 • a - x ∈ H := H.sub_mem h2a hxH
      refine ⟨?_, ?_⟩
      · rw [hmemA _ h2axH]
        exact hx.2
      · intro hA
        rw [sub_sub_cancel] at hA
        rw [hmemA x hxH] at hA
        exact hA hx.1
    · intro x _
      exact sub_sub_cancel _ _
    · intro x _
      exact sub_sub_cancel _ _
  rw [h_card]
  rw [Finset.card_sdiff, Finset.inter_comm, Finset.card_inter_vadd_neg]
