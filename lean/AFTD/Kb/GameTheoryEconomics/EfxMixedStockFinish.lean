import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockMatching

/-!
# efx_mixed_stock_finish

Topic: fair_division   Node: 7b24941165ec

Provenance: helper lemma. OP-7, IN-3667, line 3. Partial EFX improvements at increased deletion thresholds. Compare arXiv:2102.10654, Sections 3–4, and efx_five_two_spares_safe_transfer_barrier.

A plan matching enough agents that each remaining agent has a separate spare yields a disjoint partial EFX allocation in which every agent strictly gains.
-/

-- Only after matching the discarded parts do we actually assign the unused goods.
open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1600000

theorem efx_mixed_stock_finish {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {X C L Y : Table n m} (P : Parts u X C L)
    {S : Finset (Fin n)} {f : Fin n → Fin n} (H : Plan u X C L Y S f)
    (many : n ≤ S.card + (spare X).card) :
    ∃ Z, pass u Z ∧ ∀ i, win u X i (Z i) := by
  classical
  let D := univ \ S
  have card : D.card ≤ (spare X).card := by
    have eq : D.card = n - S.card := by
      rw [show D = univ \ S from rfl,card_sdiff_of_subset (subset_univ _)]
      simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card (spare X) by simpa)
  have ready (i : D) := P.ready i (e i) (e i).property
  choose A ha ga using ready
  have other (i) (hi : i ∉ S) : i ∈ D := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  let Z (i : Fin n) := if hi : i ∈ S then Y i else A ⟨i,other i hi⟩
  have zs (i) (hi : i ∈ S) : Z i = Y i := dif_pos hi
  have zd (i) (hi : i ∉ S) :
      (∃ g ∈ spare X, Z i ⊆ insert g (C i)) ∧ gets u X i (Z i) := by
    let q : D := ⟨i,other i hi⟩
    rw [show Z i = A q from dif_neg hi]
    exact ⟨⟨_,(e q).property,ha q⟩,ga q⟩
  have all (i) : win u X i (Z i) := by
    by_cases hi : i ∈ S
    · rw [zs i hi];exact H.gains i hi
    exact (zd i hi).2.2
  have rises (i) : own u Y i ≤ own u Z i := by
    by_cases hi : i ∈ S
    · unfold own;rw [zs i hi]
    unfold own;rw [H.fixed i hi];exact (all i).le
  have mix (i j) (hi : i ∈ S) (hj : j ∉ S) (ne : i ≠ j) : Disjoint (Z i) (Z j) := by
    rw [zs i hi]
    obtain ⟨g,hg,sub⟩ := (zd j hj).1
    have s : Z j ⊆ C j ∪ spare X :=
      sub.trans (insert_subset (mem_union_right _ hg) subset_union_left)
    exact (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨P.cores i j ne,P.freeC i⟩,
       disjoint_union_right.mpr ⟨(P.cross j _).symm,P.freeL _⟩⟩).mono (H.sub i hi) s
  refine ⟨Z,⟨?_,?_⟩,all⟩
  · intro i j ne
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [zs i hi,zs j hj]
        have nf : f i ≠ f j := fun eq => ne (H.distinct i hi j hj eq)
        exact (disjoint_union_left.mpr
          ⟨disjoint_union_right.mpr ⟨P.cores i j ne,P.cross i _⟩,
           disjoint_union_right.mpr ⟨(P.cross j _).symm,P.stocks _ _ nf⟩⟩).mono
             (H.sub i hi) (H.sub j hj)
      exact mix i j hi hj ne
    by_cases hj : j ∈ S
    · exact (mix j i hj hi ne.symm).symm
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
    · exact disjoint_left.mp (P.freeC j) cj (e a).property
    · exact disjoint_left.mp (P.freeC i) ci (he.symm ▸ (e b).property)
    · exact disjoint_left.mp (P.cores i j ne) ci cj
  intro i j g hg
  by_cases hj : j ∈ S
  · rw [zs _ hj] at hg ⊢
    exact (H.tests j hj i g hg).trans (rises i)
  exact ((zd _ hj).2.1 i g hg).trans (all i).le
