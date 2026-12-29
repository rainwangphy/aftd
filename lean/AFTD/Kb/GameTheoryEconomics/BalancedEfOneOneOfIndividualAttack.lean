import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneOfSortedDegrees
import AFTD.Kb.GameTheoryEconomics.BalancedDeletionPacketObstruction
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents

/-!
# balanced_ef_one_one_of_individual_attack

Topic: fair_division   Node: f4b54444ff94

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See types.md, experiment 90070 and the reduction of ef1_two_types_arbitrary_values by population residues. Alternative to the collective restriction in balanced_triple_core_single_bad. See proposals.md for the source argument.

Suppose a balanced allocation and retained cores form a valid frame with cap k as in balanced_deletion_packet_obstruction, with all omitted packets of equal size. Suppose that for each fixed observer and each fixed core there is at most one packet index such that every allowed remainder of that core extended by that packet scores strictly above the observer’s own core. Then the same profile admits a complete balanced EF[1,1] allocation.
-/

open scoped BigOperators

theorem balanced_ef_one_one_of_individual_attack_best_perm {n : ℕ} (score : Fin n → Fin n → ℝ) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, score i i ≤ score i (p i)) ∧
      ∀ q : Equiv.Perm (Fin n), (∀ i, score i i ≤ score i (q i)) →
        ∑ i, score i (q i) ≤ ∑ i, score i (p i) := by
  let P := Finset.filter (fun p : Equiv.Perm (Fin n) => ∀ i, score i i ≤ score i (p i)) Finset.univ
  have hP : P.Nonempty := ⟨Equiv.refl _, by simp [P]⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image P (fun p => ∑ i, score i (p i)) hP
  rw [Finset.mem_filter] at hp
  refine ⟨p, hp.2, fun q hq => ?_⟩
  have hq' : q ∈ P := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq⟩
  exact hmax q hq'

theorem balanced_ef_one_one_of_individual_attack_source_of_max {n : ℕ} (score : Fin n → Fin n → ℝ)
    (p : Equiv.Perm (Fin n))
    (hp : ∀ i, score i i ≤ score i (p i))
    (hmax : ∀ q : Equiv.Perm (Fin n), (∀ i, score i i ≤ score i (q i)) →
      ∑ i, score i (q i) ≤ ∑ i, score i (p i))
    (S : Finset (Fin n)) (ne : S.Nonempty) :
    ∃ j ∈ S, ∀ i ∈ S, score i (p j) ≤ score i (p i) := by
  by_contra! h
  have : Nonempty S := Finset.nonempty_coe_sort.mpr ne
  have h_envy : ∀ j : S, ∃ i : S, score i.1 (p i.1) < score i.1 (p j.1) := by
    intro j
    obtain ⟨i, hi, hlt⟩ := h j.1 j.2
    exact ⟨⟨i, hi⟩, hlt⟩
  obtain ⟨q, hq_le, ⟨u, hu_lt⟩⟩ := finite_envy_cycle_improvement (fun i j : S => score i.1 (p j.1)) h_envy
  let e : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype q
  let p' : Equiv.Perm (Fin n) := e.trans p
  have hp'_mem : ∀ i, score i i ≤ score i (p' i) := by
    intro i
    by_cases hi : i ∈ S
    · have he : e i = (q ⟨i, hi⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem q hi
      have : score i (p i) ≤ score i (p (e i)) := by
        rw [he]
        exact hq_le ⟨i, hi⟩
      exact (hp i).trans this
    · have he : e i = i := Equiv.Perm.ofSubtype_apply_of_not_mem q hi
      dsimp [p']
      rw [he]
      exact hp i
  have hsum_lt : ∑ i, score i (p i) < ∑ i, score i (p' i) := by
    have hle_all : ∀ i ∈ Finset.univ, score i (p i) ≤ score i (p' i) := by
      intro i _
      by_cases hi : i ∈ S
      · have he : e i = (q ⟨i, hi⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem q hi
        dsimp [p']
        rw [he]
        exact hq_le ⟨i, hi⟩
      · have he : e i = i := Equiv.Perm.ofSubtype_apply_of_not_mem q hi
        dsimp [p']
        rw [he]
    have hlt_u : score u.1 (p u.1) < score u.1 (p' u.1) := by
      have he : e u.1 = (q u).1 := Equiv.Perm.ofSubtype_apply_of_mem q u.2
      dsimp [p']
      rw [he]
      exact hu_lt
    exact Finset.sum_lt_sum hle_all ⟨u.1, Finset.mem_univ _, hlt_u⟩
  have hle := hmax p' hp'_mem
  linarith

theorem balanced_ef_one_one_of_individual_attack_card_le_of_sdiff_le {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α)
    (h : (Finset.univ \ A).card ≤ (Finset.univ \ B).card) :
    B.card ≤ A.card := by
  have hA := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have hB := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  omega

theorem balanced_ef_one_one_of_individual_attack {n m k : ℕ}
    (v : Port3145.Profile n m) (a : Port3145.Frame n m)
    (ha : Port3145.ok k a)
    (hs : ∀ i j, (Port3145.extra a i).card = (Port3145.extra a j).card)
    (few : ∀ i j d e,
       (∀ X, BDel.near (Port3145.slot a j d) X → X.card ≤ k → v i (a.2 i) < v i X) →
       (∀ X, BDel.near (Port3145.slot a j e) X → X.card ≤ k → v i (a.2 i) < v i X) → d = e) :
    ∃ σ : Fin m → Fin n,
      (∀ i j, (bundle_of σ i).card ≤ (bundle_of σ j).card + 1) ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        v i (bundle_of σ j \ Y) ≤ v i (bundle_of σ i \ X) := by
  obtain ⟨p, hp, hmax⟩ := balanced_ef_one_one_of_individual_attack_best_perm (fun i j => v i (a.2 j))
  let b : Port3145.Frame n m := (fun g => (Equiv.symm p) (a.1 g), fun i => a.2 (p i))
  have cells : ∀ i, bundle_of b.1 i = bundle_of a.1 (p i) :=
    fun i => bundle_of_permute_agents a.1 p i
  have hextra : ∀ i, Port3145.extra b i = Port3145.extra a (p i) := by
    intro i
    dsimp [Port3145.extra, b]
    rw [cells]
  have hslot : ∀ i d, Port3145.slot b i d = Port3145.slot a (p i) (p d) := by
    intro i d
    dsimp [Port3145.slot, b]
    rw [hextra]
  have hb : Port3145.ok k b := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [cells i, cells j]
      exact ha.1 (p i) (p j)
    · rw [cells i]
      exact ha.2 (p i)
  have hsorted : Port3145.sortedDegrees k v b := by
    intro S hne _
    obtain ⟨j, hj, h_source⟩ := balanced_ef_one_one_of_individual_attack_source_of_max (fun i j => v i (a.2 j)) p hp hmax S hne
    refine ⟨j, hj, ?_⟩
    let U := Finset.univ \ Port3145.safe k v b j
    have hU_not_safe : ∀ d ∈ U, ¬ Port3145.accept k v b (Port3145.slot b j d) := by
      intro d hd
      rw [Finset.mem_sdiff, Port3145.safe_mem] at hd
      intro hacc
      apply hd.2
      refine ⟨?_, hacc⟩
      rw [hextra, hextra]
      exact hs (p d) (p j)
    have hwit_ex : ∀ d ∈ U, ∃ t, ∀ C, BDel.near (Port3145.slot b j d) C → C.card ≤ k → v t (b.2 t) < v t C := by
      intro d hd
      have hacc := hU_not_safe d hd
      dsimp [Port3145.accept] at hacc
      push Not at hacc
      exact hacc
    choose! wit hwit using hwit_ex
    have hwit_mem : ∀ d ∈ U, wit d ∈ Finset.univ \ S := by
      intro d hd
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro h_in_S
      have h_le := h_source (wit d) h_in_S
      have hnear : BDel.near (Port3145.slot b j d) (b.2 j) := Port3145.own hb j d
      have hcard : (b.2 j).card ≤ k := (hb.2 j).2
      have hlt := hwit d hd (b.2 j) hnear hcard
      linarith
    have hwit_inj : ∀ d ∈ U, ∀ e ∈ U, wit d = wit e → d = e := by
      intro d hd e he heq
      have hblock_d := hwit d hd
      have hblock_e := hwit e he
      rw [heq] at hblock_d
      have hfew_d : ∀ X, BDel.near (Port3145.slot a (p j) (p d)) X → X.card ≤ k → v (wit e) (a.2 (wit e)) < v (wit e) X := by
        intro X hnear hcard
        rw [← hslot] at hnear
        have h1 := hp (wit e)
        have h2 := hblock_d X hnear hcard
        linarith
      have hfew_e : ∀ X, BDel.near (Port3145.slot a (p j) (p e)) X → X.card ≤ k → v (wit e) (a.2 (wit e)) < v (wit e) X := by
        intro X hnear hcard
        rw [← hslot] at hnear
        have h1 := hp (wit e)
        have h2 := hblock_e X hnear hcard
        linarith
      have hpeq := few (wit e) (p j) (p d) (p e) hfew_d hfew_e
      exact p.injective hpeq
    have hU_le : U.card ≤ (Finset.univ \ S).card :=
      Finset.card_le_card_of_injOn wit hwit_mem hwit_inj
    exact balanced_ef_one_one_of_individual_attack_card_le_of_sdiff_le _ _ hU_le
  exact balanced_ef_one_one_of_sorted_degrees v ⟨b, hb, hsorted⟩
