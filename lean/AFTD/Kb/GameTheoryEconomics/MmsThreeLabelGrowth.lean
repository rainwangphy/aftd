import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeAveragedProjection
import AFTD.Kb.GameTheoryEconomics.MmsThreeLabelExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsProjectionTwoException
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound

/-!
# mms_three_label_growth

Topic: fair_division   Node: 28e737b61563

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. Compare arXiv:2612.31277 §4 and arXiv:2502.05141 Theorem 3 on the three-agent existence guarantee. Consequence of mms_three_averaged_projection from state/campaigns/subadditive_half_mms/session6.md.

For three agents with n ≥ 3 disjoint classes and monotone self-dual rules, F is the set of feasible label pairs of the first two agents and G the set of feasible label triples. Each tuple is counted once irrespective of how many disjoint allocations it admits. Then (n−2)|F| ≤ |G|.
-/

theorem mms_three_label_growth (n m : ℕ) (hn : 3 ≤ n)
    (C : Fin 3 → Fin n → Finset (Fin m))
    (W : Fin 3 → Fin n → Finset (Fin m) → Prop)
    (F : Finset (Fin n × Fin n)) (G : Finset (Fin n × Fin n × Fin n)) :
    (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l))
    → (∀ i j, mms_self_dual (C i j) (W i j))
    → (∀ p, p ∈ F ↔ ∃ X Y, W 0 p.1 X ∧ W 1 p.2 Y ∧ Disjoint X Y)
    → (∀ t, t ∈ G ↔ ∃ X Y Z, W 0 t.1 X ∧ W 1 t.2.1 Y ∧ W 2 t.2.2 Z ∧
       Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
    (n-2) * F.card ≤ G.card := by
  classical
  intro sep dual pairs triples
  let e := Equiv.prodAssoc (Fin n) (Fin n) (Fin n)
  let Total := (F ×ˢ (Finset.univ : Finset (Fin n))).map e.toEmbedding
  have hTotal : Total.card = n * F.card := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hG_sub : G ⊆ Total := by
    intro t ht
    rw [triples] at ht
    rcases ht with ⟨X, Y, Z, h0, h1, h2, d01, d02, d12⟩
    rw [Finset.mem_map_equiv]
    simp only [Equiv.prodAssoc_symm_apply, Finset.mem_product, Finset.mem_univ, and_true, e]
    rw [pairs]
    exact ⟨X, Y, h0, h1, d01⟩
  let B := Total \ G
  have h_part : Total.card = G.card + B.card := by
    have hB : B = Total \ G := rfl
    have := Finset.card_sdiff_add_card Total G
    rw [Finset.union_eq_left.mpr hG_sub, ← hB] at this
    omega
  have bad : ∀ t, t ∈ B ↔ (t.1, t.2.1) ∈ F ∧ ¬ ∃ X Y Z, W 0 t.1 X ∧ W 1 t.2.1 Y ∧ W 2 t.2.2 Z ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
    intro t
    simp only [B, Finset.mem_sdiff, triples]
    have ht : t ∈ Total ↔ (t.1, t.2.1) ∈ F := by
      rw [Finset.mem_map_equiv]
      simp [e]
    rw [ht]
  have h_proj := mms_three_averaged_projection n m hn C W F B sep dual pairs bad
  have h_H1 : (Finset.image (fun t => (t.1, t.2.2)) B).card ≤ n * n := by
    have h := (Finset.image (fun t => (t.1, t.2.2)) B).card_le_univ
    simpa using h
  have h_H2 : (Finset.image (fun t => (t.2.1, t.2.2)) B).card ≤ n * n := by
    have h := (Finset.image (fun t => (t.2.1, t.2.2)) B).card_le_univ
    simpa using h
  choose R eq using fun i j => MmsAvg.core (W i j) (C i j) (dual i j)
  have sub (i j) : (R i j).val.C ⊆ C i j := (R i j).property _
    (by rw [eq]; exact dual i j)
  have s (i) : Pairwise fun p q => MmsAvg.Apart (R i p) (R i q) := fun p q ne =>
    (sep i ne).mono (sub i p) (sub i q)
  have feasible (p : Fin n × Fin n) : p ∈ F ↔ R 0 p.1 ≠ R 1 p.2 := by
    rw [pairs p, ←eq 0 p.1, ←eq 1 p.2, MmsTrio.two_iff]
    exact ⟨fun h e => h (by rw [e]), fun h e => h (MmsAvg.same e)⟩
  have inj0 := MmsAvg.lab_inj (s 0)
  have inj1 := MmsAvg.lab_inj (s 1)
  have gp := MmsAvg.goodPairs inj0 inj1 F feasible
  have h_S : (MmsAvg.row (R 0) ∩ MmsAvg.row (R 1)).card ≤ n := by
    have h1 : (MmsAvg.row (R 0) ∩ MmsAvg.row (R 1)).card ≤ (MmsAvg.row (R 0)).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h2 : (MmsAvg.row (R 0)).card ≤ n := by
      change (Finset.image (R 0) Finset.univ).card ≤ n
      have := Finset.card_image_le (s := Finset.univ) (f := R 0)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this
    exact h1.trans h2
  have h_sub_mul : (n - 2) * F.card = n * F.card - 2 * F.card := Nat.sub_mul n 2 F.card
  rw [h_sub_mul]
  omega
