import AFTD.Prelude

/-!
# cover_free_partition_private_part

Topic: combinatorics   Node: ad5b8613bd09

Provenance: formalization of a published result. Source: arXiv:2612.33827, Lemma 2.3

Let 2 ≤ t < k and k - 1 = r * (t - 1). Let T be an r-cover-free family of k-element subsets of Fin n. If a block A ∈ T contains a t-element subset X that belongs to at least two blocks of T, and P is a collection of at most r - 1 subsets of Fin n whose union is A \ X such that every member p ∈ P has cardinality t - 1, then at least one member p ∈ P is contained in exactly one block of T.
-/

/-- In an r-cover-free family, any partition of A \ X into at most r - 1 parts of size t - 1 for a public t-subset X ⊆ A contains a private part. -/
theorem cover_free_partition_private_part
    (n k t r : ℕ)
    (ht : 2 ≤ t) (htk : t < k)
    (hr : k - 1 = r * (t - 1))
    (T : Finset (Finset (Fin n)))
    (hT_k : ∀ B ∈ T, B.card = k)
    (hT_cf : ∀ A ∈ T, ∀ C : Finset (Finset (Fin n)), C ⊆ T \ {A} → C.card ≤ r → ¬ (A ⊆ C.biUnion id))
    (A : Finset (Fin n)) (hA : A ∈ T)
    (X : Finset (Fin n)) (hX : X ⊆ A) (hX_card : X.card = t)
    (hX_pub : 2 ≤ (T.filter (X ⊆ ·)).card)
    (P : Finset (Finset (Fin n))) (hP_union : P.biUnion id = A \ X)
    (hP_card : P.card ≤ r - 1)
    (hP_parts : ∀ p ∈ P, p.card = t - 1) :
    ∃ p ∈ P, (T.filter (p ⊆ ·)).card = 1 := by
  classical
  have hr_pos : 0 < r := by
    have ht1 : 0 < t - 1 := by omega
    have hk1 : 0 < k - 1 := by omega
    rw [hr] at hk1
    exact Nat.pos_of_mul_pos_right hk1
  have pick_other : ∀ Y : Finset (Fin n), Y ⊆ A →
      1 < (T.filter (Y ⊆ ·)).card → ∃ B ∈ T, Y ⊆ B ∧ B ≠ A := by
    intro Y hYA hcard
    have hmemA : A ∈ T.filter (Y ⊆ ·) := by
      rw [Finset.mem_filter]
      exact ⟨hA, hYA⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    rw [Finset.mem_filter] at ha hb
    by_cases haA : a = A
    · refine ⟨b, hb.1, hb.2, ?_⟩
      intro hbA
      exact hab (by rw [haA, hbA])
    · exact ⟨a, ha.1, ha.2, haA⟩
  have hX_other1 : 1 < (T.filter (X ⊆ ·)).card := by omega
  obtain ⟨BX, hBX_T, hX_BX, hBX_ne⟩ := pick_other X hX hX_other1
  have hP_subset_A : ∀ p ∈ P, p ⊆ A := by
    intro p hp x hx
    have hx_eq : x ∈ A \ X := by
      rw [← hP_union]
      exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    exact (Finset.mem_sdiff.mp hx_eq).1
  by_contra hno
  have hno_private : ∀ p ∈ P, (T.filter (p ⊆ ·)).card ≠ 1 := by
    intro p hp hcard
    exact hno ⟨p, hp, hcard⟩
  have hpick : ∀ q : {p // p ∈ P}, ∃ B ∈ T, (q : Finset (Fin n)) ⊆ B ∧ B ≠ A := by
    intro q
    have hpA : (q : Finset (Fin n)) ⊆ A := hP_subset_A q q.2
    have hA_in_filter : A ∈ T.filter ((q : Finset (Fin n)) ⊆ ·) := by
      rw [Finset.mem_filter]
      exact ⟨hA, hpA⟩
    have hne1 : (T.filter ((q : Finset (Fin n)) ⊆ ·)).card ≠ 1 :=
      hno_private q q.2
    have hgt : 1 < (T.filter ((q : Finset (Fin n)) ⊆ ·)).card := by
      have hpos : 0 < (T.filter ((q : Finset (Fin n)) ⊆ ·)).card := by
        rw [Finset.card_pos]
        exact ⟨A, hA_in_filter⟩
      omega
    exact pick_other q hpA hgt
  let f : {p // p ∈ P} → Finset (Fin n) := fun q => Classical.choose (hpick q)
  have hf_mem : ∀ q : {p // p ∈ P}, f q ∈ T := by
    intro q
    exact (Classical.choose_spec (hpick q)).1
  have hf_sub : ∀ q : {p // p ∈ P}, (q : Finset (Fin n)) ⊆ f q := by
    intro q
    exact (Classical.choose_spec (hpick q)).2.1
  have hf_ne : ∀ q : {p // p ∈ P}, f q ≠ A := by
    intro q
    exact (Classical.choose_spec (hpick q)).2.2
  let C : Finset (Finset (Fin n)) := insert BX (P.attach.image f)
  have hC_sub : C ⊆ T \ {A} := by
    intro B hB
    rw [Finset.mem_sdiff]
    constructor
    · rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact hBX_T
      · rcases Finset.mem_image.mp hB' with ⟨q, hq, rfl⟩
        exact hf_mem q
    · intro hBA
      rw [Finset.mem_singleton] at hBA
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact hBX_ne hBA
      · rcases Finset.mem_image.mp hB' with ⟨q, hq, rfl⟩
        exact hf_ne q hBA
  have hC_card : C.card ≤ r := by
    have h1 : C.card ≤ (P.attach.image f).card + 1 := Finset.card_insert_le _ _
    have h2 : (P.attach.image f).card ≤ P.attach.card := Finset.card_image_le
    have h3 : P.attach.card = P.card := Finset.card_attach
    omega
  have hC_cover : A ⊆ C.biUnion id := by
    intro x hxA
    by_cases hxX : x ∈ X
    · have hxB : x ∈ BX := hX_BX hxX
      rw [Finset.mem_biUnion]
      exact ⟨BX, Finset.mem_insert_self BX _, hxB⟩
    · have hxA_diff : x ∈ A \ X := Finset.mem_sdiff.mpr ⟨hxA, hxX⟩
      have hxP : x ∈ P.biUnion id := by
        rwa [hP_union]
      rcases Finset.mem_biUnion.mp hxP with ⟨p, hp, hxp⟩
      let q : {p // p ∈ P} := ⟨p, hp⟩
      have hf_in_C : f q ∈ C := by
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        exact ⟨q, Finset.mem_attach P q, rfl⟩
      rw [Finset.mem_biUnion]
      exact ⟨f q, hf_in_C, hf_sub q hxp⟩
  exact hT_cf A hA C hC_sub hC_card hC_cover
