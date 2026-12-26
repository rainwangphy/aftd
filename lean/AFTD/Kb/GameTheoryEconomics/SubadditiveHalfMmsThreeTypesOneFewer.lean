import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeQuotaRigidity
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsPackFamily
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsAppend
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsMono
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# subadditive_half_mms_three_types_one_fewer

Topic: fair_division   Node: 3e3f769010f3

Provenance: original. Related work: OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. Improves the denominator in subadditive_half_mms_three_equal_types under a single disagreement. Compare https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4106/ and state/campaigns/subadditive_half_mms_five/quota.md.

For positive natural k and natural m let v consist of three normalized monotone subadditive real valuations on subsets of the m goods. Normalization means zero on the empty set. Let T assign each of 3k agents to one of the three types, with each type occurring exactly k times. Suppose some set S and types i,j have v i S at least half the (3k−1)-way maximin share of type i and v j S strictly below half the (3k−1)-way maximin share of type j. There exists a complete allocation of all m goods among the 3k agents giving each agent at least half the (3k−1)-way maximin share of its type.
-/

namespace MmsDouble
open Finset

theorem slots {α : Type} [DecidableEq α] [Fintype α] {k : ℕ}
    {W : Fin 3 → Finset α → Prop} {T : Fin (3*k) → Fin 3}
    (ht : ∀ i, (List.ofFn T).count i = k)
    (good : ¬ Stop W k) :
    mms_pack_slots W ∅ univ (List.ofFn fun i => (T i,false)) := by
  unfold Stop at good
  push Not at good
  obtain ⟨i,j,l,ij,il,jl,X,Y,Z,x,y,z,xy,xz,yz,_⟩ := good
  have p : List.Perm (List.replicate k i ++ List.replicate k j ++ List.replicate k l)
      (List.ofFn T) := by
    rw [List.perm_iff_count]
    intro t
    rw [ht]
    rcases (show t = i ∨ t = j ∨ t = l by omega) with h|h|h <;>
      simp [h,List.count_replicate,ij,il,jl,ij.symm,il.symm,jl.symm]
  have pp := p.map (fun i => (i,false))
  simp only [List.map_append,List.map_replicate,List.map_ofFn,Function.comp_def] at pp
  have play {a G} (h : Pack W k a G) : mms_pack_slots W ∅ G (List.replicate k (a,false)) := by
    obtain ⟨f,v,u,d⟩ := h
    exact mms_pack_family.mpr ⟨f,fun j => ⟨u j,v j⟩,d⟩
  exact mms_pack_slots_perm pp (mms_pack_slots_mono
    (mms_pack_slots_append (mms_pack_slots_append (play x) (play y) xy)
      (play z) (disjoint_union_left.mpr ⟨xz,yz⟩)) (subset_univ _) (Subset.refl _))
end MmsDouble

open MmsDouble Finset

theorem subadditive_half_mms_three_types_one_fewer {k : ℕ} (hk : 0 < k)
    (m : ℕ) (v : Fin 3 → Finset (Fin m) → ℝ) (T : Fin (3*k) → Fin 3)
    (ht : ∀ j, (List.ofFn T).count j = k)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S S', v i (S ∪ S') ≤ v i S + v i S')
    (diff : ∃ i j S, (1 / 2 : ℝ) * maximin_share (v i) (3*k-1) ≤ v i S ∧
      v j S < (1 / 2 : ℝ) * maximin_share (v j) (3*k-1)) :
    ∃ σ : Fin m → Fin (3*k), ∀ i,
      (1 / 2 : ℝ) * maximin_share (v (T i)) (3*k-1) ≤ v (T i) (bundle_of σ i) := by
  let W (j : Fin 3) (S : Finset (Fin m)) :=
    (1 / 2 : ℝ) * maximin_share (v j) (3*k-1) ≤ v j S
  obtain ⟨C,cut⟩ := mms_share_blocks (d := 3*k-1) (by omega) v (fun i => (hv i).2.2)
  have good : ¬ Stop W k := by
    intro bad
    obtain ⟨i,j,S,x,y⟩ := diff
    obtain ⟨U,u,w⟩ := mms_three_quota_rigidity hk cut bad i j S x
    exact y.not_ge (w.trans ((hv j).2.1.2 _ _ u))
  obtain ⟨σ,s⟩ := mms_slots_to_allocation (T := T) (by omega) (slots ht good)
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨S,u,w⟩ := s i
  exact w.trans ((hv (T i)).2.1.2 _ _ u)
