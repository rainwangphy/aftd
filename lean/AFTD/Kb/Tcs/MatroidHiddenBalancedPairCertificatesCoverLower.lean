import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidHiddenRainbowPartitionCoverLower

/-!
# matroid_hidden_balanced_pair_certificates_cover_lower

Topic: algorithms   Node: 927947ae06cc

Provenance: helper lemma. The supplied-anchor hidden-class restriction of OP-1998 (arXiv:2611.23624); evidence experiment 46288.

For 2k rows, restrict balanced positive assignments to those where each of two designated halves contains every one of k colors exactly once. A pair certificate partitions the rows into k ordered pairs and supplies at most three possible colors for each pair; it accepts an assignment only when each pair has two different colors from its supplied triple. If m such certificates cover every assignment in the promise, then (k!) squared is at most m times 6 to the k. Consequently, a deterministic algorithm that must output such a certificate has a superlinear decision-tree lower bound as k grows.
-/

open Classical in
private theorem matroid_hidden_balanced_pair_certificates_cover_lower_aux
    (k : ℕ) (P : Equiv.Perm (Fin k ⊕ Fin k)) (A : Fin k → Finset (Fin k))
    (hA : ∀ i, (A i).card ≤ 3) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      ∀ i, (Sum.elim p.1 p.2 (P (Sum.inl i)), Sum.elim p.1 p.2 (P (Sum.inr i))) ∈ (A i).offDiag)).card ≤ 6^k := by
  let S : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :=
    Finset.univ.filter (fun p => ∀ i, (Sum.elim p.1 p.2 (P (Sum.inl i)), Sum.elim p.1 p.2 (P (Sum.inr i))) ∈ (A i).offDiag)
  let f : {p // p ∈ S} → ((i : Fin k) → {q : Fin k × Fin k // q ∈ (A i).offDiag}) :=
    fun p i => ⟨(Sum.elim p.1.1 p.1.2 (P (Sum.inl i)), Sum.elim p.1.1 p.1.2 (P (Sum.inr i))), by
      have hp := p.2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp i⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hpair : ∀ i, (Sum.elim p.1.1 p.1.2 (P (Sum.inl i)), Sum.elim p.1.1 p.1.2 (P (Sum.inr i)))
                 = (Sum.elim q.1.1 q.1.2 (P (Sum.inl i)), Sum.elim q.1.1 q.1.2 (P (Sum.inr i))) := by
      intro i
      have := congrArg Subtype.val (congrFun hpq i)
      simpa [f] using this
    have hF : Sum.elim p.1.1 p.1.2 = Sum.elim q.1.1 q.1.2 := by
      funext r
      cases h : P.symm r with
      | inl i =>
        have hrow : P (Sum.inl i) = r := by
          rw [← h]
          exact P.apply_symm_apply r
        have := congrArg Prod.fst (hpair i)
        rwa [hrow] at this
      | inr i =>
        have hrow : P (Sum.inr i) = r := by
          rw [← h]
          exact P.apply_symm_apply r
        have := congrArg Prod.snd (hpair i)
        rwa [hrow] at this
    apply Subtype.ext
    apply Prod.ext
    · apply Equiv.ext
      intro x
      have := congrFun hF (Sum.inl x)
      simpa using this
    · apply Equiv.ext
      intro x
      have := congrFun hF (Sum.inr x)
      simpa using this
  have hT : Fintype.card ((i : Fin k) → {q : Fin k × Fin k // q ∈ (A i).offDiag}) ≤ 6^k := by
    rw [Fintype.card_pi]
    calc ∏ i : Fin k, Fintype.card {q : Fin k × Fin k // q ∈ (A i).offDiag}
        ≤ ∏ i : Fin k, 6 := by
          apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
          intro i _
          rw [show Fintype.card {q : Fin k × Fin k // q ∈ (A i).offDiag} = ((A i).offDiag).card from Fintype.card_coe _]
          rw [Finset.offDiag_card]
          have := hA i
          interval_cases (A i).card <;> simp
      _ = 6 ^ k := by simp [Finset.prod_const, Fintype.card_fin]
  calc S.card = Fintype.card {p // p ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card ((i : Fin k) → {q : Fin k × Fin k // q ∈ (A i).offDiag}) :=
        Fintype.card_le_of_injective f hf_inj
    _ ≤ 6^k := hT

theorem matroid_hidden_balanced_pair_certificates_cover_lower
    (k m : ℕ)
    (P : Fin m → Equiv.Perm (Fin k ⊕ Fin k))
    (A : Fin m → Fin k → Finset (Fin k))
    (hA : ∀ j i, (A j i).card ≤ 3)
    (cover : ∀ (σ τ : Equiv.Perm (Fin k)), ∃ j : Fin m, ∀ i : Fin k,
      (Sum.elim σ τ) (P j (Sum.inl i)) ∈ A j i ∧
      (Sum.elim σ τ) (P j (Sum.inr i)) ∈ A j i ∧
      (Sum.elim σ τ) (P j (Sum.inl i)) ≠ (Sum.elim σ τ) (P j (Sum.inr i))) :
    (Nat.factorial k)^2 ≤ m * 6^k := by
  classical
  let S : Fin m → Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :=
    fun j => Finset.univ.filter (fun p => ∀ i,
      (Sum.elim p.1 p.2 (P j (Sum.inl i)), Sum.elim p.1 p.2 (P j (Sum.inr i))) ∈ (A j i).offDiag)
  have hS : ∀ j, (S j).card ≤ 6^k := by
    intro j
    exact matroid_hidden_balanced_pair_certificates_cover_lower_aux k (P j) (A j) (hA j)
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k))) ⊆
      Finset.univ.biUnion S := by
    intro p hp
    obtain ⟨j, hj⟩ := cover p.1 p.2
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact Finset.mem_offDiag.mpr ⟨(hj i).1, (hj i).2.1, (hj i).2.2⟩
  calc (Nat.factorial k)^2
      = Fintype.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) := by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
          ring
      _ = (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k))).card := by simp
      _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hcover
      _ ≤ ∑ j : Fin m, (S j).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin m, 6^k := by
          apply Finset.sum_le_sum
          intro j _
          exact hS j
      _ = m * 6^k := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
