import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_cyclic_residual_match

Topic: fair_division   Node: 61a9f57babc8

Provenance: helper lemma. OP-7, IN-3667, line 3. Residual assignments for efx_cyclic_spare_improvement. Compare arXiv:2102.10654, Sections 3–4.

Given the core decomposition EfxRot.Parts, assign disjoint bundles to a proper subset S of the agents, each keeping her bundle or strictly gaining. All assigned bundles pass the deletion tests at the new utilities on S and old utilities elsewhere. If they avoid the remaining agents’ cores and a reserved pool of spares of size at least the number of remaining agents, the assignment extends to partial EFX with every remaining agent strictly better off.
-/

-- Keep just enough cores and labels free to pay the missing rows. The
-- established seats may mix goods of several of the remaining cores.
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1600000

theorem efx_cyclic_residual_match {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L : Table n m} (P : Parts u X C L) (Y : Table n m)
    (S : Finset (Fin n)) (G : Bag m)
    (pool : G ⊆ spare X) (many : n ≤ S.card + G.card) (missing : S.card < n)
    (fixed : ∀ i ∉ S, Y i = X i)
    (gain : ∀ i ∈ S, Y i = X i ∨ win u X i (Y i))
    (tests : ∀ i ∈ S, EfxPriorityPool.safe u Y (Y i))
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Y i) (Y j))
    (free : ∀ i ∈ S, Disjoint (Y i) G ∧ ∀ j ∉ S, Disjoint (Y i) (C j)) :
    ∃ Z, pass u Z ∧ (∀ i, Z i = X i ∨ win u X i (Z i)) ∧
      (∃ i, win u X i (Z i)) ∧ (∀ i ∈ S, Z i = Y i) ∧ ∀ i ∉ S, win u X i (Z i) := by
  classical
  let D := univ \ S
  have card : D.card ≤ G.card := by
    have eq : D.card = n - S.card := by
      rw [show D = univ \ S from rfl,card_sdiff_of_subset (subset_univ _)]
      simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card G by simpa)
  have ready (i : D) := P.ready i (e i) (pool (e i).property)
  choose A ha ga using ready
  have other (i) (hi : i ∉ S) : i ∈ D := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  let Z (i : Fin n) := if hi : i ∈ S then Y i else A ⟨i,other i hi⟩
  have zs (i) (hi : i ∈ S) : Z i = Y i := dif_pos hi
  have zd (i) (hi : i ∉ S) :
      (∃ g ∈ G, Z i ⊆ insert g (C i)) ∧ gets u X i (Z i) := by
    let q : D := ⟨i,other i hi⟩
    rw [show Z i = A q from dif_neg hi]
    exact ⟨⟨_,(e q).property,ha q⟩,ga q⟩
  have all (i) : Z i = X i ∨ win u X i (Z i) := by
    by_cases hi : i ∈ S
    · rw [zs i hi];exact gain i hi
    exact Or.inr (zd i hi).2.2
  have rises (i) : own u Y i ≤ own u Z i := by
    by_cases hi : i ∈ S
    · unfold own;rw [zs i hi]
    unfold own;rw [fixed i hi];exact (zd i hi).2.2.le
  have mix (i j) (hi : i ∈ S) (hj : j ∉ S) : Disjoint (Z i) (Z j) := by
    rw [zs i hi]
    obtain ⟨g,hg,sub⟩ := (zd j hj).1
    have s : Z j ⊆ C j ∪ G :=
      sub.trans (insert_subset (mem_union_right _ hg) subset_union_left)
    exact (disjoint_union_right.mpr ⟨(free i hi).2 j hj,(free i hi).1⟩).mono_right s
  have neD : D.Nonempty := by
    apply card_pos.mp
    simp only [D,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ := neD
  refine ⟨Z,⟨?_,?_⟩,all,⟨r,(zd _ (mem_sdiff.mp hr).2).2.2⟩,zs,fun i hi => (zd i hi).2.2⟩
  · intro i j ne
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [zs i hi,zs j hj];exact sep _ hi _ hj ne
      exact mix i j hi hj
    by_cases hj : j ∈ S
    · exact (mix j i hj hi).symm
    let a : D := ⟨i,other i hi⟩
    let b : D := ⟨j,other j hj⟩
    have diff : (e a).val ≠ (e b).val :=
      fun eq => ne (congrArg Subtype.val (e.injective (Subtype.ext eq)))
    rw [show Z i = A a from dif_neg hi,show Z j = A b from dif_neg hj]
    refine Disjoint.mono (ha a) (ha b) ?_
    apply disjoint_left.mpr
    intro g gi gj
    rcases mem_insert.mp gi with rfl|ci <;> rcases mem_insert.mp gj with he|cj
    · exact diff he
    · exact disjoint_left.mp (P.freeC j) cj (pool (e a).property)
    · exact disjoint_left.mp (P.freeC i) ci (pool (he.symm ▸ (e b).property))
    · exact disjoint_left.mp (P.cores i j ne) ci cj
  intro i j g hg
  by_cases hj : j ∈ S
  · rw [zs _ hj] at hg ⊢
    exact (tests j hj i g hg).trans (rises i)
  apply ((zd _ hj).2.1 i g hg).trans
  rcases all i with h|w
  · rw [h]
  exact w.le
