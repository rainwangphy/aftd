import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsFiveDoublePivot
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeTypesOneFewer
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.MmsSlotsToAllocation
import AFTD.Kb.GameTheoryEconomics.MmsPackSlotsPerm
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots

/-!
# subadditive_half_mms_five_every_triple

Topic: fair_division   Node: 4ae64e5899f2

Provenance: original. Related work: OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Related results in arXiv:2502.05141 and arXiv:2612.31277 §4. Strengthens subadditive_half_mms_five_or_three_pairs from some triple to all triples with the first two entries different. See https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4106-2/ and state/campaigns/subadditive_half_mms_five/quota.md.

For any natural m and five normalized monotone subadditive real valuations indexed by Fin 5 on subsets of m goods, one of two conclusions holds. Either some complete allocation among the five agents gives every agent at least half of their own five-way maximin share, or for every ordered triple of agents i,j,l with i different from j, allowing l to be any agent including i or j, there is a complete allocation into six bundles with recipients i,i,j,j,l,l in this order, each bundle separately worth at least half the original five-way maximin share of its recipient. Normalization means zero on the empty set.
-/

open Finset

theorem subadditive_half_mms_five_every_triple (m : ℕ) (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    (∃ σ : Fin m → Fin 5, ∀ i, (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i (bundle_of σ i)) ∨
    ∀ i j l : Fin 5, i ≠ j →
      ∃ σ : Fin m → Fin 6, ∀ z, (1/2 : ℝ) * maximin_share (v (![i,i,j,j,l,l] z)) 5 ≤
        v (![i,i,j,j,l,l] z) (bundle_of σ z) := by
  classical
  let W (i : Fin 5) (S : Finset (Fin m)) := (1/2 : ℝ) * maximin_share (v i) 5 ≤ v i S
  obtain ⟨C,cut⟩ := mms_share_blocks (d := 5) (by decide) v (fun i => (hv i).2.2)
  apply or_iff_not_imp_left.mpr
  intro no i j l ij
  have diff : ∃ S, W i S ∧ ¬ W j S := by
    by_contra! same
    let e := Equiv.swap (0 : Fin 5) i
    let f := e.trans (Equiv.swap (e 1) j)
    have e0 : e 0 = i := by simp [e]
    have ei : i ≠ e 1 := e0 ▸ e.injective.ne (by decide : (0 : Fin 5) ≠ 1)
    have f0 : f 0 = i := by
      change Equiv.swap (e 1) j (e 0) = i
      rw [e0,Equiv.swap_apply_of_ne_of_ne ei ij]
    have f1 : f 1 = j := by simp [f]
    have h := mms_five_double_pivot cut i (f 2) (f 3) (f 4)
    have p : mms_pack_slots W ∅ univ (List.ofFn fun t => (f t,false)) := by
      rw [show List.ofFn (fun t => (f t,false)) =
        [(f 0,false),(f 1,false),(f 2,false),(f 3,false),(f 4,false)] by rfl,f0,f1]
      obtain ⟨A,a,x,u,B,b,y,w,rest⟩ := h
      exact ⟨A,a,x,u,B,b,same B y,w,rest⟩
    have perm : (List.ofFn fun t => (f t,false)).Perm (List.ofFn fun t : Fin 5 => (t,false)) :=
      Equiv.Perm.ofFn_comp_perm f (fun t => (t,false))
    obtain ⟨σ,g⟩ := mms_slots_to_allocation (T := id) (by decide) (mms_pack_slots_perm perm p)
    apply no
    refine ⟨σ,fun a => ?_⟩
    obtain ⟨S,s,q⟩ := g a
    exact q.trans ((hv a).2.1.2 _ _ s)
  obtain ⟨S,u,w⟩ := diff
  let b : Fin 3 → Fin 5 := ![i,j,l]
  let T : Fin (3*2) → Fin 3 := ![0,0,1,1,2,2]
  have count : ∀ j, (List.ofFn T).count j = 2 := by unfold T; decide
  obtain ⟨σ,g⟩ := subadditive_half_mms_three_types_one_fewer (by decide : 0 < 2) m
    (fun a => v (b a)) T count (fun a => hv (b a)) ⟨0,1,S,u,lt_of_not_ge w⟩
  refine ⟨σ,fun z => ?_⟩
  have eq : ![i,i,j,j,l,l] z = b (T z) := by fin_cases z <;> rfl
  rw [eq]
  exact g z
