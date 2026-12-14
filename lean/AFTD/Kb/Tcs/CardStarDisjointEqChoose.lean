import AFTD.Prelude

/-!
# card_star_disjoint_eq_choose

Topic: combinatorics   Node: c91fe732e3f6

Provenance: helper lemma. arXiv:2612.08455 Proof of Proposition 6

For any natural numbers n and k with 1 ≤ k, any element v : Fin n, and any subset B ⊆ Fin n of cardinality k not containing v, the number of subsets A ⊆ Fin n of cardinality k containing v and disjoint from B is equal to Nat.choose (n - k - 1) (k - 1).
-/

/-- The number of k-element subsets containing a fixed element and disjoint from a given k-element subset avoiding that element is choose (n - k - 1) (k - 1). -/
theorem card_star_disjoint_eq_choose (n k : ℕ) (hk : 1 ≤ k) (v : Fin n) (B : Finset (Fin n))
    (hB : B.card = k) (hv : v ∉ B) :
    ((((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun A => v ∈ A ∧ Disjoint A B)).card) = Nat.choose (n - k - 1) (k - 1) := by
  classical
  let S : Finset (Fin n) := (Finset.univ \ B).erase v
  let T : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun A => v ∈ A ∧ Disjoint A B)
  let U : Finset (Finset (Fin n)) := S.powersetCard (k - 1)
  have hS_card : S.card = n - k - 1 := by
    have hv_mem : v ∈ Finset.univ \ B := by
      simp [hv]
    have hcard : (Finset.univ \ B : Finset (Fin n)).card = n - k := by
      have h := Finset.card_sdiff_add_card_eq_card (s := B) (t := (Finset.univ : Finset (Fin n)))
        (Finset.subset_univ B)
      rw [hB] at h
      simp at h
      omega
    change ((Finset.univ \ B).erase v).card = n - k - 1
    rw [Finset.card_erase_of_mem hv_mem, hcard]
  have hTU : T.card = U.card := by
    refine Finset.card_nbij (fun A : Finset (Fin n) => A.erase v) ?_ ?_ ?_
    · intro A hA
      change A ∈ T at hA
      change A ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun A => v ∈ A ∧ Disjoint A B) at hA
      rw [Finset.mem_filter] at hA
      obtain ⟨hApow, hvA, hdisj⟩ := hA
      rw [Finset.mem_powersetCard] at hApow
      obtain ⟨hAsub, hAcard⟩ := hApow
      change A.erase v ∈ U
      change A.erase v ∈ S.powersetCard (k - 1)
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        obtain ⟨hxv, hxA⟩ := Finset.mem_erase.mp hx
        have hxnotB : x ∉ B := (Finset.disjoint_left.mp hdisj) hxA
        change x ∈ (Finset.univ \ B).erase v
        exact Finset.mem_erase.mpr ⟨hxv,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnotB⟩⟩
      · rw [Finset.card_erase_of_mem hvA, hAcard]
    · intro A hA A' hA' heq
      change A ∈ T at hA
      change A' ∈ T at hA'
      change A ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun A => v ∈ A ∧ Disjoint A B) at hA
      change A' ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun A => v ∈ A ∧ Disjoint A B) at hA'
      rw [Finset.mem_filter] at hA hA'
      have hvA : v ∈ A := hA.2.1
      have hvA' : v ∈ A' := hA'.2.1
      have heq' : A.erase v = A'.erase v := heq
      calc
        A = insert v (A.erase v) := (Finset.insert_erase hvA).symm
        _ = insert v (A'.erase v) := by rw [heq']
        _ = A' := Finset.insert_erase hvA'
    · intro C hC
      change C ∈ U at hC
      change C ∈ S.powersetCard (k - 1) at hC
      rw [Finset.mem_powersetCard] at hC
      obtain ⟨hCsub, hCcard⟩ := hC
      have hv_not_S : v ∉ S := by
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have hvC : v ∉ C := fun h => hv_not_S (hCsub h)
      refine ⟨insert v C, ?_, ?_⟩
      · change insert v C ∈ T
        change insert v C ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun A => v ∈ A ∧ Disjoint A B)
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro x _
            exact Finset.mem_univ x
          · rw [Finset.card_insert_of_notMem hvC, hCcard]
            omega
        · refine ⟨Finset.mem_insert_self v C, ?_⟩
          rw [Finset.disjoint_left]
          intro x hx hxB
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxC
          · exact hv hxB
          · have hxS : x ∈ S := hCsub hxC
            change x ∈ (Finset.univ \ B).erase v at hxS
            exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hxS).2).2 hxB
      · exact Finset.erase_insert hvC
  calc
    T.card = U.card := hTU
    _ = Nat.choose S.card (k - 1) := Finset.card_powersetCard (k - 1) S
    _ = Nat.choose (n - k - 1) (k - 1) := by rw [hS_card]
