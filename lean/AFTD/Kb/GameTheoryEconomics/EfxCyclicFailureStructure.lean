import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxRainbowForcedOrder
import AFTD.Kb.GameTheoryEconomics.EfxPriorityCompressedTour
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition
import AFTD.Kb.GameTheoryEconomics.EfxCyclicImprovementOrTrades
import AFTD.Kb.GameTheoryEconomics.EfxMixedStockSink
import AFTD.Kb.GameTheoryEconomics.EfxCyclicFragmentTrade

/-!
# efx_cyclic_failure_structure

Topic: fair_division   Node: f6e235d2d69c

Provenance: helper lemma. OP-7, IN-3667, line 3. Combine the matched stock and fragment trade conditions for efx_cyclic_spare_improvement. Compare arXiv:2102.10654, Section 4.

Start from a disjoint envy-free allocation with positive additive values, n ≥ 5 and at least n−3 spares. On a cyclic ordering p of the agents only the successor can win a deletion-safe offer in a donor seat plus any one spare. If no partial EFX allocation strictly improves every row, there is a decomposition as in EfxRot.Parts with every donor seat exactly the disjoint union of the successor’s core and the donor’s stock. At least n−4 different stocks each have a directed cycle of objections to core deletions. For each of those stocks some redistribution of goods of the cores alone strictly improves a nonempty group over their own cores, preserves every other core seat, and changes only agents wanting their own core with that stock above their original utility.
-/

-- Recover the cyclic indices from the winning offers. Enlarge each
-- stock to the entire complement of the outgoing core in its old seat.
open scoped Classical
open Finset EfxReach EfxPriorityPool EfxRainbow EfxRot
set_option maxHeartbeats 1500000

theorem efx_cyclic_failure_structure {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (X : Table n m) (p : ℕ → Fin n) (hn : 5 ≤ n)
    (hu : ∀ i g, 0 < u i g) (hx : is_partial_allocation X)
    (ef : ∀ i j, ¬win u X i (X j))
    (spares : n ≤ (spare X).card + 3) (cy : tour univ p)
    (only : ∀ r : ℕ, ∀ g ∈ spare X, ∀ j, sends u X (p r) g j → j = p (r+1))
    (no : ¬∃ Z, pass u Z ∧ ∀ i, win u X i (Z i)) :
    ∃ C L : Table n m, Parts u X C L ∧ (∀ r : ℕ, X (p r) = C (p (r+1)) ∪ L (p r)) ∧
      ∃ J : Finset (Fin n), n ≤ J.card + 4 ∧ ∀ j ∈ J,
        ¬orderly u X C L j ∧ trades u C (univ.filter fun i => win u X i (C i ∪ L j)) := by
  classical
  have ne : (spare X).Nonempty := card_pos.mp (by omega)
  obtain ⟨C,K,P,located,subK⟩ :=
    efx_cyclic_offer_decomposition u X p (by omega) hu hx ef ne cy only
  obtain ⟨g,hg⟩ := ne
  choose f hf using fun i => basic u X hu i hg
  have stepF (r : ℕ) : f (p r) = p (r+1) := only r g hg _ (hf _)
  choose d hd using located
  have left (i) : f (d i) = i := by
    obtain ⟨r,_,e⟩ := cy.2.2 (d i) (mem_univ _)
    obtain ⟨A,sa,ga⟩ := P.ready i g hg
    have h : sends u X (d i) g i :=
      ⟨A,sa.trans (insert_subset_insert _ (hd i).1),ga⟩
    rw [← e] at h ⊢
    exact (stepF _).trans (only r g hg _ h).symm
  have inj : Function.Injective f :=
    (Finite.injective_iff_surjective).mpr (fun i => ⟨d i,left i⟩)
  have inv (j) : d (f j) = j := inj (left (f j))
  have inX (j) : C (f j) ⊆ X j := by simpa only [inv j] using (hd (f j)).1
  let L (j) := X j \ C (f j)
  have lower (j) : K j ⊆ L j := fun t ht =>
    mem_sdiff.mpr ⟨subK _ ht,fun c => disjoint_left.mp (P.cross _ _) c ht⟩
  have upper (j) : L j ⊆ X j := sdiff_subset
  have cross (i j) : Disjoint (C i) (L j) := by
    by_cases eq : d i = j
    · subst j;unfold L;rw [left];exact disjoint_sdiff_self_right
    exact (hx _ _ eq).mono (hd _).1 (upper j)
  have Q : Parts u X C L := by
    refine ⟨hu,P.cores,fun i j ij => (hx i j ij).mono (upper i) (upper j),
      cross,P.freeC,?_,?_,P.fav,?_,P.ready⟩
    · intro j
      exact disjoint_left.mpr (fun _ ht hs => (mem_filter.mp hs).2 j (upper _ ht))
    · intro i j
      exact (EfxRot.mono hu i (upper j)).trans (le_of_not_gt (ef i j))
    intro i
    exact lt_of_lt_of_le (P.desire i) (EfxRot.mono hu _
      (union_subset_union (Subset.refl _) (lower i)))
  refine ⟨C,L,Q,?_,(efx_cyclic_improvement_or_trades Q spares).resolve_left no⟩
  intro r
  rw [← stepF r,union_comm]
  exact (sdiff_union_of_subset (inX _)).symm
