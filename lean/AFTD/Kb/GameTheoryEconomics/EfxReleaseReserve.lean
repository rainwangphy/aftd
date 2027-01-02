import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseSingleton
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers

/-!
# efx_release_reserve

Topic: fair_division   Node: 1518cac8a1ed

Provenance: original. Related work: OP-7, IN-4063. Compare efx_reserved_pile_iff, efx_hall_pile_start and the envy cycle argument used in finite_envy_cycle_improvement. Contrast arXiv:2102.10654 §4, arXiv:2612.45371 §7. Experiment 103668. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n,m,k, strictly positive real values u on Fin n by Fin m and any agent e, suppose best k u e X. Use the definitions of EfxRelease. A table X with best k u e X partitions all goods into nonempty occupied bundles for the agents other than e and a free pile X e of at least k+2 goods. The occupied bundles are mutually EFX. No other such table gives all occupied agents weakly more and one strictly more. Suppose |X e| ≥ 2k+1 and some T contained in X e with |T|+k ≤ |X e| satisfies cap u e X e T, so the omitted agent values T at least as highly as every one-good deletion of every occupied bundle. Then reserve k u holds. There is a partial EFX allocation Y and a disjoint set U of exactly k spare goods together covering all goods. Every agent values her own bundle at least as highly as U. There is one recipient a such that for every g in U, every agent other than a passes the EFX test against Y a with g inserted, keeping her own bundle.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
set_option maxHeartbeats 1800000
open Finset EfxTwin EfxDeficit EfxRelease
namespace EfxRelease
variable {n m k : ℕ} {u : Row n m} {e : Fin n} {X : Table n m} {B D : Bag m}

def reserve (k : ℕ) (u : Row n m) :=
  ∃ (Y : Table n m) (U : Bag m) (a : Fin n),
    is_partial_allocation Y ∧ (∀ i j, i ≠ j → Pass (u i) (Y i) (Y j)) ∧
    (∀ i, Disjoint U (Y i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ Y i) ∧
    (∀ i, val u i U ≤ val u i (Y i)) ∧ U.card = k ∧
    ∀ g ∈ U, ∀ i, i ≠ a → Pass (u i) (Y i) (insert g (Y a))

lemma pay_pair {A L : Bag m} (i : Fin n) (hu : ∀ i g, 0 < u i g)
    (sz : L.card ≤ 2) (le : ∀ x ∈ L, val u i {x} ≤ val u i A) :
    Pass (u i) A L := by
  intro g gl
  have len : (L.erase g).card ≤ 1 := by rw [card_erase_of_mem gl];omega
  by_cases yes : (L.erase g).Nonempty
  · obtain ⟨x,hx⟩ := yes
    have sub : L.erase g ⊆ {x} :=
      fun y hy => mem_singleton.mpr (card_le_one.mp len y hy x hx)
    exact (monotone hu i sub).trans (le x (mem_erase.mp hx).2)
  exact (monotone hu i (show L.erase g ⊆ {g} from fun x hx => (yes ⟨x,hx⟩).elim)).trans (le g gl)

lemma subclear (hu : ∀ i g, 0 < u i g) (opt : best k u e X)
    (sub : D ⊆ X e) (lt : D.card + k ≤ (X e).card) : clear u e X D := by
  intro i ie g gd
  apply cover_two_less hu opt ((erase_subset _ _).trans sub) _ i ie
  rw [card_erase_of_mem gd]
  have := card_pos.mpr (show D.Nonempty from ⟨g,gd⟩)
  omega

lemma makeReserve (hu : ∀ i g, 0 < u i g) (opt : best k u e X)
    (big : 2*k+1 ≤ (X e).card)
    (ce : cap u e X e B)
    (hi : ∀ W : Bag m, W ⊆ X e → W.card + k ≤ (X e).card → val u e W ≤ val u e B)
    (sub : D ⊆ X e) (len : D.card + k = (X e).card)
    (q : Equiv.Perm (Fin n)) (Y : Table n m) (yy : Y = dropin X e D ∘ q)
    (inc : ∀ i, i ≠ e → val u i (X i) ≤ val u i (Y i))
    (pay : val u e B ≤ val u e (Y e))
    (who : (∀ W : Bag m, W ⊆ X e → W.card + k = (X e).card → cheap u e X W) ∨
      (∃ z, z ≠ e ∧ (X z).card = 1 ∧ cheap u e X (X z) ∧ val u e (X z) ≤ val u e (Y e))) :
    reserve k u := by
  classical
  let U := X e \ D
  have yu (i) : Y i = dropin X e D (q i) := by rw [yy];rfl
  have yl (i) : Y i ⊆ X (q i) := by
    rw [yu,dropin]
    split
    next h => rwa [h]
    exact Subset.rfl
  have dis : is_partial_allocation Y := fun i j ne =>
    (opt.1.1.1 _ _ (q.injective.ne ne)).mono (yl i) (yl j)
  have outside (i) : Disjoint U (Y i) := by
    by_cases qe : q i = e
    · rw [yu,dropin,if_pos qe];exact sdiff_disjoint
    exact (opt.1.1.1 e _ (Ne.symm qe)).mono sdiff_subset (yl i)
  have whole (g) : g ∈ U ∨ ∃ i, g ∈ Y i := by
    obtain ⟨j,gj⟩ := opt.1.1.2 g
    by_cases je : j = e
    · subst j
      by_cases gd : g ∈ D
      · exact .inr ⟨q.symm e,by simpa [yu,dropin] using gd⟩
      exact .inl (mem_sdiff.mpr ⟨gj,gd⟩)
    exact .inr ⟨q.symm j,by simpa [yu,dropin,je] using gj⟩
  have sz : U.card = k := by unfold U;rw [card_sdiff_of_subset sub];omega
  have low (W : Bag m) (s : W ⊆ X e) (l : W.card + k + 1 ≤ (X e).card)
      (i) : val u i W ≤ val u i (Y i) := by
    by_cases ie : i = e
    · subst i; exact (hi W s (by omega)).trans pay
    exact (cover_two_less hu opt s l i ie).trans (inc i ie)
  have fair (i j : Fin n) (_ : i ≠ j) : Pass (u i) (Y i) (Y j) := by
    rw [yu j,dropin]
    split
    next _ =>
      intro g gd
      apply low _ ((erase_subset _ _).trans sub)
      rw [card_erase_of_mem gd]
      have := card_pos.mpr (show D.Nonempty from ⟨g,gd⟩)
      omega
    next ne =>
      intro g gj
      by_cases ie : i = e
      · subst i; exact (ce _ ne g gj).trans pay
      exact (opt.1.2.2 i ie _ ne g gj).trans (inc i ie)
  have pool := low U sdiff_subset (by omega)
  rcases who with cheapAll | ⟨z,ze,one,ok,pz⟩
  · refine ⟨Y,U,q.symm e,dis,fair,outside,whole,pool,sz,?_⟩
    intro g gu i _ x hx
    have eq : Y (q.symm e) = D := by simp [yu,dropin]
    rw [eq] at hx ⊢
    have s := (erase_subset x (insert g D)).trans (insert_subset (mem_sdiff.mp gu).1 sub)
    have l : ((insert g D).erase x).card + k = (X e).card := by
      rw [card_erase_of_mem hx,card_insert_of_notMem (mem_sdiff.mp gu).2];omega
    by_cases ie : i = e
    · subst i;exact (hi _ s l.le).trans pay
    exact (cheapAll _ s l i ie).trans (inc i ie)
  refine ⟨Y,U,q.symm z,dis,fair,outside,whole,pool,sz,?_⟩
  intro g gu i _
  have eq : Y (q.symm z) = X z := by simp [yu,dropin,ze]
  rw [eq]
  apply pay_pair i hu
  · have := card_insert_le g (X z);omega
  intro x hx
  rcases mem_insert.mp hx with h|h
  · subst x;exact low _ (singleton_subset_iff.mpr (mem_sdiff.mp gu).1)
      (by rw [card_singleton];have := opt.2.1;omega) i
  apply (monotone hu i (singleton_subset_iff.mpr h)).trans
  by_cases ie : i = e
  · subst i; exact pz
  exact (ok i ie).trans (inc i ie)
end EfxRelease

theorem efx_release_reserve {n m k : ℕ} {u : EfxRelease.Row n m} {e : Fin n}
    {X : EfxRelease.Table n m} (hu : ∀ i g, 0 < u i g) (opt : best k u e X)
    (big : 2*k+1 ≤ (X e).card) {T : Bag m} (sub : T ⊆ X e)
    (len : T.card + k ≤ (X e).card) (ce : cap u e X e T) :
    reserve k u := by
  classical
  let F := (X e).powersetCard ((X e).card-k)
  obtain ⟨W,tw,sw,lw⟩ := exists_subsuperset_card_eq sub
    (show T.card ≤ (X e).card-k by omega) (by omega)
  obtain ⟨B,bm,mx⟩ := F.exists_max_image (val u e) ⟨W,mem_powersetCard.mpr ⟨sw,lw⟩⟩
  obtain ⟨sb,lb⟩ := mem_powersetCard.mp bm
  have bl : B.card + k = (X e).card := by omega
  have high (D : Bag m) (s : D ⊆ X e) (l : D.card + k ≤ (X e).card) :
      val u e D ≤ val u e B := by
    obtain ⟨V,dv,sv,lv⟩ := exists_subsuperset_card_eq s
      (show D.card ≤ (X e).card-k by omega) (by omega)
    exact (monotone hu e dv).trans (mx _ (mem_powersetCard.mpr ⟨sv,lv⟩))
  have cp : cap u e X e B := fun j je x hx => (ce j je x hx).trans (high T sub len)
  by_cases all : ∀ D : Bag m, D ⊆ X e → D.card + k = (X e).card → cheap u e X D
  · refine makeReserve hu opt big cp high sb bl (Equiv.refl _) (dropin X e B) rfl ?_
      (by simp [dropin]) (.inl all)
    intro i ie; simp [dropin,ie]
  unfold cheap at all
  push Not at all
  obtain ⟨D,sd,dl,i,ie,gt⟩ := all
  have size := opt.2.1
  obtain ⟨q,r,one⟩ := efx_release_singleton opt sd (card_pos.mp (by omega))
    (subclear hu opt sd dl.le) dl.le ⟨i,ie,gt⟩
  by_cases lo : val u e (X (q e)) ≤ val u e B
  · have pay : val u e B ≤ val u e (dropin X e B e) := by simp [dropin]
    refine makeReserve hu opt big cp high sb bl (Equiv.refl _) (dropin X e B) rfl ?_
      pay (.inr ⟨q e,r.1,one,r.2.2,lo.trans pay⟩)
    intro a ae; simp [dropin,ae]
  let Y := dropin X e D ∘ q
  have eq : Y e = X (q e) := by simp [Y,dropin,r.1]
  have pe : val u e (X (q e)) ≤ val u e (Y e) := by rw [eq]
  exact makeReserve hu opt big cp high sd dl q Y rfl r.2.1.1
    ((le_of_not_ge lo).trans pe) (.inr ⟨q e,r.1,one,r.2.2,pe⟩)
