import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseComparison
import AFTD.Kb.GameTheoryEconomics.EfxReleaseCrossedOffers
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_comparison_exists

Topic: fair_division   Node: 38e0c09ad8ba

Provenance: helper lemma. OP-7, IN-4063. From the question after experiment 103955, using minimal wanted subsets twice at the initial payments. Compare the interchangeable options in efx_terminal_pair_options and the vacancy proof in arXiv:2612.45371 §3. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For n at least two and m at least n, any strictly positive real additive u, any agent e and monotone real bundle scores f i, there exists a table X satisfying both EfxRelease.scopeBest f u e X and EfxRelease.clear u e X (X e). That is, the other agents' payment vector is Pareto maximal among full partitions with their seats nonempty and mutually EFX and some agent i other than e scoring X e at least as highly as X i under f i. Every regular agent also passes all deletions of the free pile X e.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
set_option maxHeartbeats 1500000
open Finset EfxTwin EfxRelease
namespace EfxRelease

lemma seed_witness {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (u : Row n m) (hu : ∀ i g, 0 < u i g) (e : Fin n)
    (v : Fin n → Bag m → ℝ) (mv : ∀ i, Monotone (v i)) :
    ∃ X, occupied u e X ∧ scopeTest v e X := by
  classical
  have aux : ∃ h : Fin n, h ≠ e := by
    by_cases k : e.val = 0
    · exact ⟨⟨1,by omega⟩,fun eq => by have : 1 = e.val := congrArg Fin.val eq;omega⟩
    exact ⟨⟨0,by omega⟩,fun eq => k (congrArg Fin.val eq.symm)⟩
  obtain ⟨h,he⟩ := aux
  let a : Fin n → Fin m := fun i => ⟨i.val,by omega⟩
  have ai : Function.Injective a := by
    intro i j eq
    exact Fin.ext (show i.val = j.val from congrArg (fun x : Fin m => x.val) eq)
  have sel : ∃ f : Fin n → Fin m, Function.Injective f ∧ v h {f h} ≤ v h {f e} := by
    rcases le_total (v h {a h}) (v h {a e}) with le|le
    · exact ⟨a,ai,le⟩
    exact ⟨a ∘ Equiv.swap e h,ai.comp (Equiv.swap e h).injective,by simpa using le⟩
  obtain ⟨f,inj,le⟩ := sel
  let W := (univ : Finset (Fin n)).erase e
  let P := (univ : Bag m) \ W.image f
  let Z : Table n m := fun i => if i = e then P else {f i}
  have ze : Z e = P := if_pos rfl
  have zi (i) (ne : i ≠ e) : Z i = {f i} := if_neg ne
  have nz (i) (ne : i ≠ e) : f i ∉ P := fun mem =>
    (mem_sdiff.mp mem).2 (mem_image.mpr ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩)
  have occ : occupied u e Z := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i j ij
      refine disjoint_left.mpr ?_
      intro g gi gj
      by_cases ie : i = e
      · subst i
        rw [ze] at gi
        rw [zi _ ij.symm] at gj
        exact nz _ ij.symm ((mem_singleton.mp gj) ▸ gi)
      rw [zi _ ie] at gi
      have eq := mem_singleton.mp gi
      by_cases je : j = e
      · subst j
        rw [ze] at gj
        exact nz _ ie (eq ▸ gj)
      rw [zi _ je] at gj
      exact ij (inj (eq.symm.trans (mem_singleton.mp gj)))
    · intro g
      by_cases gw : g ∈ W.image f
      · obtain ⟨i,iw,rfl⟩ := mem_image.mp gw
        exact ⟨i,by rw [zi _ (mem_erase.mp iw).1]; exact mem_singleton_self _⟩
      exact ⟨e,by rw [ze]; exact mem_sdiff.mpr ⟨mem_univ _,gw⟩⟩
    · intro i ie
      rw [zi _ ie]
      exact singleton_nonempty _
    intro i ie j je g gj
    rw [zi _ je] at gj ⊢
    rw [mem_singleton.mp gj,erase_singleton]
    exact monotone hu i (empty_subset (Z i))
  have mem : f e ∈ P := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    obtain ⟨b,bw,eq⟩ := mem_image.mp hit
    exact (mem_erase.mp bw).1 (inj eq)
  refine ⟨Z,occ,h,he,?_⟩
  rw [zi h he,ze]
  exact le.trans (mv h (singleton_subset_iff.mpr mem))
end EfxRelease

theorem efx_release_comparison_exists {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (u : EfxRelease.Row n m) (hu : ∀ i g, 0 < u i g) (e : Fin n)
    (f : Fin n → Bag m → ℝ) (mf : ∀ i, Monotone (f i)) :
    ∃ X, scopeBest f u e X ∧ clear u e X (X e) := by
  obtain ⟨X,ox,sx⟩ := seed_witness hn hm u hu e f mf
  obtain ⟨Y,oy,_⟩ := above ox sx
  exact ⟨Y,oy,(efx_release_comparison hu mf).1 Y oy⟩
