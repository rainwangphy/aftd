import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsConnectedAllocation
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsPathConnected

/-!
# path_efc_envy_freeable_upper

Topic: fair_division   Node: a1a8395d2ffe

Provenance: helper lemma. Balanced consecutive blocks and the assignment lemma PersonalTop.reassign from common_rank_below_top_efx_envy_freeable. Upper bound in the connected path variant of OP-4563.

For natural numbers n, m and k with m at most n times k and n nonnegative monotone valuations on the subsets of the m goods, there exists a complete allocation connected on the path which is both EFk and envy-freeable.
-/

open Finset

theorem path_efc_envy_freeable_upper {n m k : ℕ} (hm : m ≤ n*k)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ A : Fin m → Fin n, is_connected_allocation A ∧ allocation_is_efc k v A ∧
        allocation_is_envy_freeable v A := by
  classical
  have pos (x : Fin m) : 0 < k := Nat.pos_of_ne_zero (fun e => by
    subst k; rw [Nat.mul_zero] at hm; exact (Nat.not_lt_zero _) (x.isLt.trans_le hm))
  let B := fun x : Fin m => (⟨x.val / k, (Nat.div_lt_iff_lt_mul (pos x)).mpr
    (x.isLt.trans_le hm)⟩ : Fin n)
  obtain ⟨π,p,nn,he⟩ := PersonalTop.reassign B v
  let A := π.symm ∘ B
  have fiber (i) : allocation_bundle A i = allocation_bundle B (π i) := by
    ext; simp [allocation_bundle,A,Equiv.symm_apply_eq]
  have slot (i) (x : Fin m) : x ∈ bundle_of A i ↔ x.val / k = (π i).val := by
    change x ∈ allocation_bundle A i ↔ _
    rw [fiber]
    simp [allocation_bundle,B,Fin.ext_iff]
  refine ⟨A,?_,?_,p,nn,?_⟩
  · intro i x hx y hy z l r
    rw [slot] at hx hy ⊢
    exact le_antisymm ((Nat.div_le_div_right r).trans hy.le)
      (hx.ge.trans (Nat.div_le_div_right l))
  · intro i j
    have bound : (allocation_bundle A j).card ≤ k := by
      have sub : Set.InjOn (fun x : Fin m => x.val % k) (allocation_bundle A j : Set (Fin m)) := by
        intro x hx y hy eq
        have dx := (slot j x).mp hx
        have dy := (slot j y).mp hy
        have ex := Nat.mod_add_div x.val k
        have ey := Nat.mod_add_div y.val k
        change x.val % k = y.val % k at eq
        rw [dx,eq] at ex
        rw [dy] at ey
        exact Fin.ext (ex.symm.trans ey)
      have small : (allocation_bundle A j).image (fun x => x.val % k) ⊆ range k := by
        intro t ht
        obtain ⟨x,_,rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (Nat.mod_lt _ (pos x))
      simpa only [card_image_of_injOn sub,card_range] using card_le_card small
    refine ⟨_,Subset.rfl,bound,?_⟩
    rw [sdiff_self]
    exact (hv i).2 _ _ (empty_subset _)
  intro i j
  rw [fiber,fiber]
  exact he i j
