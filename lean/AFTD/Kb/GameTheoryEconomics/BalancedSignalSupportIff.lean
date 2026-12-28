import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.BalancedEfOneOneBinary
import AFTD.Kb.GameTheoryEconomics.BalancedSignalLevelsIff
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_signal_support_iff

Topic: fair_division   Node: 87a37d93d170

Provenance: helper lemma. IN-3145, OP-3985. Balanced Fair Division, arXiv:2612.29275 Theorems 2–3, §7. Compare Fair Division with a Secretive Agent, arXiv:1811.10859 §5.1. For balanced_ef_one_one_arbitrary_valuations_exists.

For fixed values of all but one agent s, balanced EF[1,1] allocations exist for every real valuation of s exactly when some nonempty set of signals supports itself. Each member must be obtainable by s after at most one deletion in a balanced allocation satisfying all the other agents, such that each rival bundle has a deletion in the same set. The allocations can differ between members.
-/

open Finset BDel Sig3145
namespace Sig3145
variable {n m : ℕ} (s : Fin n) (v : Fin n → Out m → ℝ)
lemma stable : ∃ k, layer s v k ⊆ layer s v (k+1) := by
  classical
  let f := fun k => (layer s v k).toFinset.card
  have hf : ∃ z, ∃ i, f i = z := ⟨_,0,rfl⟩
  obtain ⟨i,h⟩ := Nat.find_spec hf
  have sub := decreasing s v (Nat.le_succ i)
  have le : f i ≤ f (i+1) := h.le.trans (Nat.find_min' hf ⟨i+1,rfl⟩)
  have eq := eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr sub) le
  refine ⟨i,?_⟩
  exact Set.toFinset_subset_toFinset.mp eq.ge
end Sig3145

theorem balanced_signal_support_iff {n m : ℕ} (s : Fin n) (v : Fin n → Out m → ℝ) :
    (∀ w : Out m → ℝ, ∃ σ : Fin m → Fin n, balanced σ ∧
      ∀ i j : Fin n, ∃ X ⊆ bundle_of σ i, ∃ Y ⊆ bundle_of σ j,
        X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        Function.update v s w i (bundle_of σ j \ Y) ≤ Function.update v s w i (bundle_of σ i \ X))
    ↔ ∃ S : Set (Out m), S.Nonempty ∧ S ⊆ step s v S := by
  classical
  constructor
  · intro all
    obtain ⟨k,sub⟩ := stable s v
    refine ⟨layer s v k,?_,sub⟩
    apply (balanced_signal_levels_iff s v k).mp
    intro w
    obtain ⟨σ,bal,comp⟩ := all (fun x => (w x).val)
    have ok : ready s v σ := by
      refine ⟨bal,fun i ne j => ?_⟩
      simpa only [Function.update_of_ne ne] using comp i j
    let A := (bundle_of σ s).powerset.filter (fun x => near (bundle_of σ s) x)
    obtain ⟨x,hx,best⟩ := exists_max_image A w
      ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),self_near _⟩⟩
    refine ⟨σ,ok,x,(mem_filter.mp hx).2,fun j _ => ?_⟩
    obtain ⟨X,hX,Y,hY,cX,cY,le⟩ := comp s j
    simp only [Function.update_self, Nat.cast_le] at le
    have left : near (bundle_of σ s) (bundle_of σ s \ X) :=
      ⟨sdiff_subset,by rwa [Finset.sdiff_sdiff_eq_self hX]⟩
    exact ⟨_,⟨sdiff_subset,by rwa [Finset.sdiff_sdiff_eq_self hY]⟩, le_trans (Fin.mk_le_mk.mpr le)
      (best _ (mem_filter.mpr ⟨mem_powerset.mpr left.1,left⟩))⟩
  · rintro ⟨S,live,sub⟩ w
    obtain ⟨x,hx,best⟩ := exists_max_image S.toFinset w (Set.toFinset_nonempty.mpr live)
    obtain ⟨σ,⟨bal,ok⟩,own,riv⟩ := sub (Set.mem_toFinset.mp hx)
    refine ⟨σ,bal,fun i j => ?_⟩
    by_cases h : i = s
    · subst i
      by_cases e : j = s
      · subst j
        exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,le_rfl⟩
      obtain ⟨y,hy,hyS⟩ := riv j e
      refine ⟨_,sdiff_subset,_,sdiff_subset,own.2,hy.2,?_⟩
      rw [Function.update_self,Finset.sdiff_sdiff_eq_self own.1,Finset.sdiff_sdiff_eq_self hy.1]
      exact best y (Set.mem_toFinset.mpr hyS)
    simpa only [Function.update_of_ne h] using ok i h j
