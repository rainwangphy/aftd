import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSingletonFloorRigidity
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_pair_floor_obstruction

Topic: fair_division   Node: 9cf043884fae

Provenance: original. Related work: IN-4034, OP-7. Steps 70, 72, 84 and efx_efficient_blocked_sharp. Compare arXiv:2612.45371 Section 4 on partial payments and arXiv:2503.01368 Section 5 on fixed extensions. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiment 103086.

For every integer t ≥ 3 there exist strictly positive real additive values w on 2t+1 agents and 4t+(t−1)+1 goods, a disjoint partial assignment X of pairs to all agents, and a set U of t−2 goods disjoint from every pair and covering all remaining goods. For every agent the value of her pair is at least the value of each singleton and of all of U together. X satisfies EFX for all distinct agents. Moreover EfxDepth.Start w 1 holds, meaning there exists a possibly different partial EFX assignment with a nonempty pool of at most n−3 goods, no agent envying the pool, with each spare separately insertable at some recipient so that every other agent passes every deletion test at that recipient. Yet every complete EFX assignment pays at least one agent strictly less than some singleton in her row.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin

theorem efx_pair_floor_obstruction (t : ℕ) (ht : 3 ≤ t) :
    ∃ (w : Fin (2*t+1) → Fin (4*t+(t-1)+1) → ℝ)
      (X : Fin (2*t+1) → Bag (4*t+(t-1)+1)) (U : Bag (4*t+(t-1)+1)),
      (∀ i g, 0 < w i g) ∧ is_partial_allocation X ∧
      (∀ i, (X i).card = 2) ∧ (∀ i, Disjoint U (X i)) ∧
      (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧ U.card = t - 2 ∧
      (∀ i g, w i g ≤ EfxTwin.V (w i) (X i)) ∧
      (∀ i j, i ≠ j → Pass (w i) (X i) (X j)) ∧
      (∀ i, EfxTwin.V (w i) U ≤ EfxTwin.V (w i) (X i)) ∧
      EfxDepth.Start w 1 ∧
      ∀ σ, is_efx_goods w σ → ∃ i g, EfxTwin.V (w i) (bundle_of σ i) < w i g := by
  classical
  obtain ⟨w,Y,P,hp,d,y,sz,free,cov,num,low,eq⟩ := efx_singleton_floor_rigidity t ht
  have fair := ((eq Y).mpr ⟨∅,empty_subset _,by simp,by simpa using y,fun _ _ => rfl⟩).2.2
  have zero (a) (ha : a ∈ P) : a ≠ 0 :=
    fun e => disjoint_left.mp (free 0) ha (by rw [y,e]; simp)
  let Z (g) (i : Fin (2*t+1)) := if i = 0 then insert 0 ({g} : Bag (4*t+(t-1)+1)) else Y i
  have zr (g i) (ne : i ≠ 0) : Z g i = Y i := if_neg ne
  have zz (g) : Z g 0 = insert 0 {g} := if_pos rfl
  have sub (g i) : Y i ⊆ Z g i := by
    by_cases e : i = 0
    · subst i
      rw [y,zz]
      simp
    rw [zr _ _ e]
  have valid (g) (hg : g ∈ P) := (eq (Z g)).mpr ⟨{g},singleton_subset_iff.mpr hg,
    by simp,zz g,zr g⟩
  have non : P.Nonempty := card_pos.mp (by omega)
  have start : EfxDepth.Start w 1 := by
    refine ⟨Y,P,d,fair,free,cov,low,non,by omega,EfxDepth.singleton_iff.mpr ?_⟩
    intro g hg
    refine ⟨0,fun i ne => ?_⟩
    have ok := (valid g hg).2.2 i 0 ne
    rwa [zr _ _ ne,zz,← pair_comm,← y] at ok
  obtain ⟨g,hg⟩ := non
  have ne := zero g hg
  obtain ⟨dz,pay,fz⟩ := valid g hg
  refine ⟨w,Z g,P.erase g,hp,dz,?_,?_,?_,?_,pay,fz,?_,start,?_⟩
  · intro i
    by_cases e : i = 0
    · subst i
      rw [zz,card_insert_of_notMem (by simp [ne.symm]),card_singleton]
    rw [zr _ _ e,sz _ e]
  · intro i
    by_cases e : i = 0
    · subst i
      rw [zz]
      exact disjoint_left.mpr fun a ha h => (mem_insert.mp h).elim
        (zero _ (mem_erase.mp ha).2) (fun e => (mem_erase.mp ha).1 (mem_singleton.mp e))
    rw [zr _ _ e]
    exact (free i).mono_left (erase_subset _ _)
  · intro a
    by_cases e : a = g
    · exact .inr ⟨0,by simp [zz,e]⟩
    rcases cov a with t|⟨i,t⟩
    · exact .inl (mem_erase.mpr ⟨e,t⟩)
    exact .inr ⟨i,sub g i t⟩
  · rw [card_erase_of_mem hg,num]
    omega
  · intro i
    have mono {A B : Bag (4*t+(t-1)+1)} (inc : A ⊆ B) :
        EfxTwin.V (w i) A ≤ EfxTwin.V (w i) B :=
      sum_le_sum_of_subset_of_nonneg inc (fun x _ _ => (hp i x).le)
    exact (mono (erase_subset _ _)).trans ((low i).trans (mono (sub _ _)))
  intro σ fair'
  by_contra! paid
  have dj : is_partial_allocation (bundle_of σ) := by
    intro i j ne
    exact disjoint_left.mpr fun a ai aj => ne ((mem_filter.mp ai).2.symm.trans (mem_filter.mp aj).2)
  obtain ⟨D,_,ds,ez,old⟩ := (eq _).mp ⟨dj,paid,fair'⟩
  have le : P ⊆ D := by
    intro a ha
    have mem : a ∈ bundle_of σ (σ a) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    by_cases e : σ a = 0
    · rw [e,ez] at mem
      exact (mem_insert.mp mem).resolve_left (zero a ha)
    rw [old _ e] at mem
    exact (disjoint_left.mp (free _) ha mem).elim
  have count := card_le_card le
  omega
