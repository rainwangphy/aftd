import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_cyclic_fragment_trade

Topic: fair_division   Node: 502f9dc3576e

Provenance: helper lemma. OP-7, IN-3667, line 3. The obstruction left by efx_orderly_stock_improvement. Compare arXiv:2102.10654, Sections 3–4.

Let C be a disjoint table, D a nonempty group of agents, and A i a part of each core C i for i in D. Suppose for every i in D there is a member k of D who prefers A i to A k. Then some disjoint redistribution using only the union of the cores fixes everyone outside D, strictly improves at least one row, and preserves or strictly improves each row. Here preservation means keeping the same set.
-/

-- A stable family of offers gives a trade of pieces of the cores.
-- Only the recipients in the trade move, without using any stock or spare.
namespace EfxRot
open Finset EfxReach EfxPriorityPool
variable {n m : ℕ}
def trades (u : Fin n → Fin m → ℝ) (C : Table n m) (D : Finset (Fin n)) : Prop :=
  ∃ W : Table n m, is_partial_allocation W ∧
    (∀ i, W i ⊆ univ.biUnion C) ∧ (∀ i, W i = C i ∨ win u C i (W i)) ∧
    (∃ i, win u C i (W i)) ∧ (∀ i ∉ D, W i = C i)
end EfxRot

open Finset EfxReach EfxPriorityPool EfxRot
set_option maxHeartbeats 1400000

theorem efx_cyclic_fragment_trade {n m : ℕ} {u : Fin n → Fin m → ℝ}
    {C : Table n m} {D : Finset (Fin n)} (hx : is_partial_allocation C) (hd : D.Nonempty)
    (A : Table n m) (sub : ∀ i ∈ D, A i ⊆ C i)
    (wanted : ∀ i ∈ D, ∃ k ∈ D, EfxPriorityPool.val u k (A k) < EfxPriorityPool.val u k (A i)) :
    trades u C D := by
  classical
  let good (R : Finset (Fin n)) := R.Nonempty ∧
    ∀ i ∈ R, ∃ k ∈ R, EfxPriorityPool.val u k (A k) < EfxPriorityPool.val u k (A i)
  let M := D.powerset.filter good
  have ne : M.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hd,wanted⟩⟩
  obtain ⟨R,hr,mn⟩ := M.exists_min_image card ne
  obtain ⟨rd,rne,cl⟩ := mem_filter.mp hr
  have rsub := mem_powerset.mp rd
  -- Select one destination per fragment first. Minimality ensures that this
  -- still covers R, so the inverse selections below are injective.
  obtain ⟨a₀,_⟩ := hd
  let _ : Nonempty (Fin n) := ⟨a₀⟩
  choose! f hf better using cl
  have onto (i) (hi : i ∈ R) : ∃ j ∈ R, f j = i := by
    by_contra hn
    have away (j) (hj : j ∈ R) : f j ∈ R.erase i :=
      mem_erase.mpr ⟨fun eq => hn ⟨j,hj,eq⟩,hf j hj⟩
    have hle := mn (R.erase i) (mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset i R).trans rsub),⟨f i,away i hi⟩,
      fun j hj => ⟨f j,away j (mem_of_mem_erase hj),better j (mem_of_mem_erase hj)⟩⟩)
    exact (card_erase_lt_of_mem hi).not_ge hle
  choose! p hp fp using onto
  let B (i) := if i ∈ R then A i else ∅
  let q (i) := if i ∈ R then p i else i
  have bsub (i) : B i ⊆ C i := by
    unfold B;split
    · next h => exact sub i (rsub h)
    exact empty_subset _
  have inj : Function.Injective q := by
    intro i j eq
    unfold q at eq
    split at eq <;> split at eq
    · next hi hj => exact (fp i hi).symm.trans ((congrArg f eq).trans (fp j hj))
    · next hi hj => exact (hj (eq ▸ hp i hi)).elim
    · next hi hj => exact (hi (eq.symm ▸ hp j hj)).elim
    exact eq
  let W (i) := C i \ B i ∪ B (q i)
  have stay (i) (hi : i ∉ R) : W i = C i := by simp [W,B,q,hi]
  have strict (i) (hi : i ∈ R) : win u C i (W i) := by
    have lt := better (p i) (hp i hi)
    rw [fp i hi] at lt
    have pi : p i ≠ i := by intro e;rw [e] at lt;exact lt_irrefl _ lt
    have dis : Disjoint (C i \ B i) (B (q i)) :=
      (hx _ _ (show i ≠ q i by simpa [q,hi] using pi.symm)).mono sdiff_subset (bsub _)
    have eq : EfxPriorityPool.val u i (C i \ B i) + EfxPriorityPool.val u i (B i) =
        own u C i := sum_sdiff (bsub i)
    have splitW : EfxPriorityPool.val u i (W i) =
        EfxPriorityPool.val u i (C i \ B i) + EfxPriorityPool.val u i (B (q i)) := sum_union dis
    unfold win
    rw [splitW,← eq]
    exact add_lt_add_right (by simpa [B,q,hi,hp i hi] using lt) _
  have cross (i j) : Disjoint (C i \ B i) (B j) := by
    by_cases e : i = j
    · subst j;exact disjoint_sdiff_self_left
    exact (hx i j e).mono sdiff_subset (bsub _)
  obtain ⟨a,ha⟩ := rne
  refine ⟨W,?_,?_,?_,⟨a,strict _ ha⟩,fun i hi => stay i (mt (@rsub i) hi)⟩
  · intro i j ne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨(hx i j ne).mono sdiff_subset sdiff_subset,cross _ _⟩,
      disjoint_union_right.mpr ⟨(cross _ _).symm,
        (hx _ _ (inj.ne ne)).mono (bsub _) (bsub _)⟩⟩
  · intro i
    exact union_subset (sdiff_subset.trans (subset_biUnion_of_mem C (mem_univ i)))
      ((bsub _).trans (subset_biUnion_of_mem C (mem_univ (q i))))
  intro i
  by_cases hi : i ∈ R
  · exact Or.inr (strict _ hi)
  exact Or.inl (stay _ hi)
