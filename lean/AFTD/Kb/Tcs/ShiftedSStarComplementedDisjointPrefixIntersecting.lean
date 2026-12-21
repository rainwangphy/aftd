import AFTD.Prelude
import AFTD.Kb.Tcs.IsSStarComplemented
import AFTD.Kb.Tcs.IsShifted

/-!
# shifted_s_star_complemented_disjoint_prefix_intersecting

Topic: combinatorics   Node: 8b9b9ff065b9

Provenance: helper lemma. arXiv:2612.24373 Proposition 1.5 proof (lines 1810-1813)

Let k >= 3, s >= 1, and n >= 2*k + s. Let F be a family of k-element subsets of Fin n that is s-star-complemented and shifted. Then the subfamily of sets in F that are disjoint from {i : Fin n | (i : Nat) < s} is an intersecting family.
-/

private lemma shifted_s_star_complemented_disjoint_prefix_intersecting_shift_mem
    {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hshift : is_shifted ℱ) :
    ∀ (m : ℕ) (A S : Finset (Fin n)),
      A ∈ ℱ → A.card = S.card → (A \ S).card = m →
      (∀ x ∈ S \ A, ∀ y ∈ A \ S, x < y) → S ∈ ℱ := by
  intro m
  induction m with
  | zero =>
      intro A S hA hcard hdm hlt
      have hdiff_empty : A \ S = ∅ := Finset.card_eq_zero.mp hdm
      have hsub : A ⊆ S := by
        intro x hx
        by_contra hxS
        have hxAS : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
        rw [hdiff_empty] at hxAS
        exact Finset.notMem_empty x hxAS
      have hAS : A = S := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      rw [← hAS]
      exact hA
  | succ m ih =>
      intro A S hA hcard hdm hlt
      have hcardpos : 0 < (A \ S).card := by omega
      have hne : (A \ S).Nonempty := Finset.card_pos.mp hcardpos
      have hSne : (S \ A).Nonempty := by
        by_contra hnon
        have hSAempty : S \ A = ∅ := by
          by_contra h
          exact hnon (Finset.nonempty_iff_ne_empty.mpr h)
        have hSA : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hSAempty
        have hSAeq : S = A := Finset.eq_of_subset_of_card_le hSA (le_of_eq hcard)
        have hAempty : A \ S = ∅ := by
          rw [hSAeq]
          exact Finset.sdiff_self A
        rw [hAempty] at hcardpos
        exact lt_irrefl 0 hcardpos
      obtain ⟨x, hx⟩ := hSne
      obtain ⟨y, hy⟩ := hne
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      have hxy : x < y := hlt x hx y hy
      have hBmem : insert x (A.erase y) ∈ ℱ := hshift A hA x y hxy hyA hxA
      have hx_erase : x ∉ A.erase y := by
        rw [Finset.mem_erase]
        exact fun h => hxA h.2
      have hcardB : (insert x (A.erase y)).card = A.card := by
        rw [Finset.card_insert_of_notMem hx_erase, Finset.card_erase_of_mem hyA]
        have : 0 < A.card := Finset.card_pos.mpr ⟨y, hyA⟩
        omega
      have hcardB' : (insert x (A.erase y)).card = S.card := by
        rw [hcardB, hcard]
      have hBdiffS : (insert x (A.erase y)) \ S = (A \ S).erase y := by
        ext z
        by_cases hzx : z = x
        · subst hzx
          simp [hxS]
        · by_cases hzS : z ∈ S
          · simp [hzS]
          · simp [Finset.mem_sdiff, Finset.mem_erase, hzx, hzS]
      have hyAS : y ∈ A \ S := Finset.mem_sdiff.mpr ⟨hyA, hyS⟩
      have hcardBS : (insert x (A.erase y) \ S).card = m := by
        rw [hBdiffS, Finset.card_erase_of_mem hyAS, hdm]
        omega
      have hltB : ∀ u ∈ S \ (insert x (A.erase y)),
          ∀ v ∈ (insert x (A.erase y)) \ S, u < v := by
        intro u hu v hv
        have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
        have huB : u ∉ insert x (A.erase y) := (Finset.mem_sdiff.mp hu).2
        have hvB : v ∈ insert x (A.erase y) := (Finset.mem_sdiff.mp hv).1
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        have huA : u ∉ A := by
          intro huA
          by_cases huy : u = y
          · subst huy
            exact hyS huS
          · have huerase : u ∈ A.erase y := Finset.mem_erase.mpr ⟨huy, huA⟩
            exact huB (Finset.mem_insert_of_mem huerase)
        have hvA : v ∈ A := by
          rcases Finset.mem_insert.mp hvB with hvx | hvera
          · subst hvx
            exact absurd hxS hvS
          · exact (Finset.mem_erase.mp hvera).2
        exact hlt u (Finset.mem_sdiff.mpr ⟨huS, huA⟩) v (Finset.mem_sdiff.mpr ⟨hvA, hvS⟩)
      exact ih (insert x (A.erase y)) S hBmem hcardB' hcardBS hltB

/-- In a shifted s-star-complemented family of k-sets with n >= 2k+s, the subfamily disjoint from the first s elements is intersecting. -/
theorem shifted_s_star_complemented_disjoint_prefix_intersecting
    (k s n : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) (hn : 2 * k + s ≤ n)
    (ℱ : Finset (Finset (Fin n)))
    (hℱ : ℱ ⊆ (Finset.univ : Finset (Fin n)).powersetCard k)
    (hsc : is_s_star_complemented s ℱ)
    (hshift : is_shifted ℱ) :
    ((ℱ.filter (fun F => ∀ i : Fin n, (i : ℕ) < s → i ∉ F) : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))).Intersecting := by
  intro A hA B hB hAB
  rw [Finset.mem_coe] at hA hB
  let P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < s)
  have hsle : s ≤ n := by omega
  have hPcard : P.card = s := by
    have h1 : Fintype.card { i : Fin n // (i : ℕ) < s } = P.card := by
      dsimp [P]
      exact Fintype.card_subtype (fun i : Fin n => (i : ℕ) < s)
    have h2 : Fintype.card { i : Fin n // (i : ℕ) < s } = Fintype.card (Fin s) :=
      Fintype.card_congr (Fin.castLEquiv hsle).symm
    rw [Fintype.card_fin] at h2
    exact h1.symm.trans h2
  have hAℱ : A ∈ ℱ := (Finset.mem_filter.mp hA).1
  have hApre : ∀ i : Fin n, (i : ℕ) < s → i ∉ A := (Finset.mem_filter.mp hA).2
  have hBℱ : B ∈ ℱ := (Finset.mem_filter.mp hB).1
  have hBpre : ∀ i : Fin n, (i : ℕ) < s → i ∉ B := (Finset.mem_filter.mp hB).2
  have hAcard : A.card = k := (Finset.mem_powersetCard.mp (hℱ hAℱ)).2
  have hBcard : B.card = k := (Finset.mem_powersetCard.mp (hℱ hBℱ)).2
  have hAdisjP : Disjoint A P := by
    rw [Finset.disjoint_left]
    intro x hxA hxP
    have hxlt : (x : ℕ) < s := by simpa [P] using hxP
    exact hApre x hxlt hxA
  have hBdisjP : Disjoint B P := by
    rw [Finset.disjoint_left]
    intro x hxB hxP
    have hxlt : (x : ℕ) < s := by simpa [P] using hxP
    exact hBpre x hxlt hxB
  let U : Finset (Fin n) := A ∪ P
  have hUcard : U.card = k + s := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hAdisjP, hAcard, hPcard]
  have hBdisjU : Disjoint B U := by
    dsimp [U]
    rw [Finset.disjoint_union_right]
    exact ⟨hAB.symm, hBdisjP⟩
  obtain ⟨T, hTle, hTcover⟩ := hsc B hBℱ
  have hTUle : (T ∩ U).card ≤ s :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hTle
  have hUTcard : (U \ T).card = U.card - (T ∩ U).card := Finset.card_sdiff
  have hkle : k ≤ (U \ T).card := by
    rw [hUTcard, hUcard]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hkle
  have hSsubU : S ⊆ U := hSsub.trans Finset.sdiff_subset
  have hScross : ∀ x ∈ S \ A, ∀ y ∈ A \ S, x < y := by
    intro x hx y hy
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
    have hxU : x ∈ U := hSsubU hxS
    have hxAP : x ∈ A ∪ P := by simpa [U] using hxU
    have hxP : x ∈ P := by
      rcases Finset.mem_union.mp hxAP with hxA' | hxP'
      · exact absurd hxA' hxA
      · exact hxP'
    have hxlt : (x : ℕ) < s := by simpa [P] using hxP
    have hyP : y ∉ P := (Finset.disjoint_left.mp hAdisjP) hyA
    have hynotlt : ¬ (y : ℕ) < s := by
      intro hylt
      exact hyP (by simp [P, hylt])
    have hyge : s ≤ (y : ℕ) := Nat.le_of_not_lt hynotlt
    exact (Fin.lt_def).mpr (lt_of_lt_of_le hxlt hyge)
  have hSℱ : S ∈ ℱ :=
    shifted_s_star_complemented_disjoint_prefix_intersecting_shift_mem hshift
      (A \ S).card A S hAℱ (by rw [hAcard, hScard]) rfl hScross
  have hSdisjB : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro x hxS hxB
    have hxU : x ∈ U := hSsubU hxS
    exact (Finset.disjoint_left.mp hBdisjU) hxB hxU
  have hSdisjT : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    have hxUT := hSsub hxS
    exact (Finset.mem_sdiff.mp hxUT).2 hxT
  exact (hTcover S hSℱ hSdisjB) (disjoint_comm.mp hSdisjT)
