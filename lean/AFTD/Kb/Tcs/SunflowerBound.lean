import AFTD.Prelude
import AFTD.Kb.Tcs.IsSunflower
import AFTD.Kb.Tcs.IsSunflowerEmptyCoreIffPairwiseDisjoint

/-!
# sunflower_bound

Topic: information   Node: 40c399ae5619

Provenance: formalization of a published result. Source: scout/2612-06173-asymptotically-tight-bound-for-traceability-codes-of-genera.md:167

For r ≥ 0 and m ≥ 2, every family of more than r! * (m - 1)^r distinct r-element sets contains an m-member sunflower.
-/

lemma sunflower_bound_lift {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α)
    (G : Finset (Finset α)) (K : Finset α)
    (hGsub : G ⊆ (F.filter (x ∈ ·)).image (·.erase x))
    (hGsun : IsSunflower G K) :
    let G' := G.image (insert x)
    G' ⊆ F ∧ G'.card = G.card ∧ IsSunflower G' (insert x K) := by
  intro G'
  have hxnot : ∀ e ∈ G, x ∉ e := by
    intro e he
    have heL := hGsub he
    rw [Finset.mem_image] at heL
    obtain ⟨s, hs, rfl⟩ := heL
    exact Finset.notMem_erase x s
  have hG'sub : G' ⊆ F := by
    intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨e, heG, rfl⟩ := hA
    have heL := hGsub heG
    rw [Finset.mem_image] at heL
    obtain ⟨s, hs, rfl⟩ := heL
    rw [Finset.mem_filter] at hs
    rw [Finset.insert_erase hs.2]
    exact hs.1
  have hinj : Set.InjOn (fun e => insert x e) (G : Set (Finset α)) := by
    intro e1 he1 e2 he2 heq
    have h1 := hxnot e1 he1
    have h2 := hxnot e2 he2
    have h := congrArg (·.erase x) heq
    dsimp at h
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at h
  have hG'card : G'.card = G.card := Finset.card_image_of_injOn hinj
  refine ⟨hG'sub, hG'card, ?_⟩
  constructor
  · intro A hA
    rw [Finset.mem_image] at hA
    obtain ⟨e, heG, rfl⟩ := hA
    exact Finset.insert_subset_insert x (hGsun.1 e heG)
  · intro A hA B hB hAB
    rw [Finset.mem_image] at hA hB
    obtain ⟨e1, he1, rfl⟩ := hA
    obtain ⟨e2, he2, rfl⟩ := hB
    have hne : e1 ≠ e2 := by
      rintro rfl
      exact hAB rfl
    rw [← Finset.insert_inter_distrib, hGsun.2 e1 he1 e2 he2 hne]

/-- A family of more than r! * (m - 1)^r distinct r-element sets contains an m-member sunflower. -/
theorem sunflower_bound {α : Type*} [DecidableEq α] {r m : ℕ} (hm : 2 ≤ m) (F : Finset (Finset α)) (hunif : ∀ A ∈ F, A.card = r) (hcard : r.factorial * (m - 1) ^ r < F.card) : ∃ G ⊆ F, G.card = m ∧ ∃ K, IsSunflower G K := by
  have _ := hm
  induction r generalizing F with
  | zero =>
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      have := hunif A hA
      rw [Finset.card_eq_zero] at this
      rw [this]
      exact Finset.mem_singleton_self ∅
    have hle : F.card ≤ 1 := by
      calc F.card ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton ∅
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hcard
    omega
  | succ n ih =>
    let P := F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    have hPnonempty : P.Nonempty := by
      use ∅
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset F, fun A hA => False.elim (Finset.notMem_empty A hA)⟩
    obtain ⟨M, hMP, hMmax⟩ := Finset.exists_max_image P Finset.card hPnonempty
    rw [Finset.mem_filter, Finset.mem_powerset] at hMP
    have hMF : M ⊆ F := hMP.1
    have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := hMP.2
    have hMmax' : ∀ M' ⊆ F, (∀ A ∈ M', ∀ B ∈ M', A ≠ B → Disjoint A B) → M'.card ≤ M.card := by
      intro M' hM'sub hM'disj
      have hM'P : M' ∈ P := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hM'sub, hM'disj⟩
      exact hMmax M' hM'P
    by_cases hmM : m ≤ M.card
    · obtain ⟨G, hGM, hGcard⟩ := Finset.exists_subset_card_eq hmM
      refine ⟨G, hGM.trans hMF, hGcard, ∅, ?_⟩
      rw [isSunflower_empty_core_iff_pairwise_disjoint]
      intro A hA B hB hAB
      exact hMdisj A (hGM hA) B (hGM hB) hAB
    · have hMcard_le : M.card ≤ m - 1 := Nat.le_sub_one_of_lt (not_le.mp hmM)
      let U := M.biUnion id
      have hUcard : U.card ≤ (m - 1) * (n + 1) := by
        calc U.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
        _ = ∑ A ∈ M, (n + 1) := Finset.sum_congr rfl (fun A hA => hunif A (hMF hA))
        _ = M.card * (n + 1) := by simp
        _ ≤ (m - 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) hMcard_le
      have hcov : ∀ B ∈ F, ∃ x ∈ U, x ∈ B := by
        intro B hB
        by_contra! hnot
        have hdisjB : ∀ A ∈ M, Disjoint B A := by
          intro A hA
          rw [Finset.disjoint_iff_ne]
          intro x hxB y hyA heq
          subst heq
          have : x ∈ U := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
          exact (hnot x this) hxB
        have hBnotM : B ∉ M := by
          intro hBM
          have hBcard := hunif B hB
          have : B.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := this
          exact (hnot x (Finset.mem_biUnion.mpr ⟨B, hBM, hx⟩)) hx
        have hM'disj : ∀ A ∈ insert B M, ∀ C ∈ insert B M, A ≠ C → Disjoint A C := by
          intro A hA C hC hne
          rw [Finset.mem_insert] at hA hC
          rcases hA with rfl | hA <;> rcases hC with rfl | hC
          · contradiction
          · exact hdisjB C hC
          · exact (hdisjB A hA).symm
          · exact hMdisj A hA C hC hne
        have hM'sub : insert B M ⊆ F := Finset.insert_subset hB hMF
        have hcard' := hMmax' (insert B M) hM'sub hM'disj
        rw [Finset.card_insert_of_notMem hBnotM] at hcard'
        omega
      have hle_sum : F.card ≤ ∑ x ∈ U, (F.filter (x ∈ ·)).card := by
        have hsub : F ⊆ U.biUnion (fun x => F.filter (x ∈ ·)) := by
          intro B hB
          obtain ⟨x, hxU, hxB⟩ := hcov B hB
          rw [Finset.mem_biUnion]
          exact ⟨x, hxU, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
        calc F.card ≤ (U.biUnion (fun x => F.filter (x ∈ ·))).card := Finset.card_le_card hsub
        _ ≤ ∑ x ∈ U, (F.filter (x ∈ ·)).card := Finset.card_biUnion_le
      have hex_x : ∃ x ∈ U, Nat.factorial n * (m - 1) ^ n < (F.filter (x ∈ ·)).card := by
        by_contra! h
        have hsum_le : ∑ x ∈ U, (F.filter (x ∈ ·)).card ≤ U.card * (Nat.factorial n * (m - 1) ^ n) := by
          calc ∑ x ∈ U, (F.filter (x ∈ ·)).card ≤ ∑ x ∈ U, (Nat.factorial n * (m - 1) ^ n) :=
                Finset.sum_le_sum (fun x hx => h x hx)
          _ = U.card * (Nat.factorial n * (m - 1) ^ n) := by simp
        have hfac : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := by
          rw [Nat.factorial_succ, mul_comm]
        have h1 : U.card * (Nat.factorial n * (m - 1) ^ n) ≤ ((m - 1) * (n + 1)) * (Nat.factorial n * (m - 1) ^ n) :=
          Nat.mul_le_mul_right _ hUcard
        have h2 : ((m - 1) * (n + 1)) * (Nat.factorial n * (m - 1) ^ n) = Nat.factorial (n + 1) * (m - 1) ^ (n + 1) := by
          rw [hfac, pow_succ]
          ring
        omega
      obtain ⟨x, -, hx_card⟩ := hex_x
      let L := (F.filter (x ∈ ·)).image (·.erase x)
      have hLunif : ∀ e ∈ L, e.card = n := by
        intro e he
        rw [Finset.mem_image] at he
        obtain ⟨A, hA, rfl⟩ := he
        rw [Finset.mem_filter] at hA
        rw [Finset.card_erase_of_mem hA.2, hunif A hA.1]
        exact Nat.succ_sub_one n
      have hLcard_eq : L.card = (F.filter (x ∈ ·)).card := by
        apply Finset.card_image_of_injOn
        intro A hA B hB heq
        rw [Finset.mem_coe, Finset.mem_filter] at hA hB
        dsimp at heq
        have h1 : insert x (A.erase x) = A := Finset.insert_erase hA.2
        have h2 : insert x (B.erase x) = B := Finset.insert_erase hB.2
        rw [← h1, ← h2, heq]
      have hLcard : Nat.factorial n * (m - 1) ^ n < L.card := by
        rwa [hLcard_eq]
      obtain ⟨G_L, hG_Lsub, hG_Lcard, K, hK⟩ := ih L hLunif hLcard
      have hlift := sunflower_bound_lift F x G_L K hG_Lsub hK
      refine ⟨G_L.image (insert x), hlift.1, by rw [hlift.2.1, hG_Lcard], insert x K, hlift.2.2⟩
