import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.FiniteEnvyCycleImprovement
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers

/-!
# efx_release_singleton

Topic: fair_division   Node: dad074f2f5c3

Provenance: helper lemma. OP-7, IN-4063. Compare efx_reserved_pile_iff, efx_hall_pile_start and the envy cycle argument used in finite_envy_cycle_improvement. Contrast arXiv:2102.10654 §4, arXiv:2612.45371 §7. Experiment 103668. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Use the definitions of EfxRelease. A table X with best k u e X partitions all goods into nonempty occupied bundles for the agents other than e and a free pile X e of at least k+2 goods. The occupied bundles are mutually EFX. No other such table gives all occupied agents weakly more and one strictly more. For arbitrary natural n,m,k and any real values u, suppose best k u e X holds. Let D be a nonempty subset of X e with |D|+k ≤ |X e|. Assume clear u e X D, meaning that every occupied agent can afford every single deletion of D, and wanted u e X D, meaning that some occupied agent strictly prefers D to her own bundle. Then there is a permutation q of Fin n with improvement u e X D q and |X (q e)|=1. This improvement moves e to a different seat that no occupied agent envies and makes the occupied agents Pareto better off when replacing seat e by D and assigning seat q i to each row i.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
namespace EfxRelease
open Finset

lemma release_perm {n : ℕ} (e : Fin n) (w : Fin n → Fin n → ℝ)
    (hn : ∀ q : Equiv.Perm (Fin n), q e = e →
      (∀ i, i ≠ e → w i i ≤ w i (q i)) →
      (∃ i, i ≠ e ∧ w i i < w i (q i)) → False)
    (has : ∃ j, j ≠ e ∧ w j j < w j e) :
    ∃ q : Equiv.Perm (Fin n), q e ≠ e ∧
      (∀ i, i ≠ e → w i i ≤ w i (q i)) ∧
      (∃ i, i ≠ e ∧ w i i < w i (q i)) ∧
      ∀ i, i ≠ e → w i (q e) ≤ w i i := by
  classical
  let F := univ.filter fun R : Finset (Fin n) =>
    e ∉ R ∧ ∀ j ∈ insert e R, ∃ q : Equiv.Perm (Fin n), q e = j ∧
      ∀ i, i ≠ e → q i ≠ i → i ∈ R ∧ w i i < w i (q i)
  have init : ∅ ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,notMem_empty _,?_⟩
    intro j hj
    have eq : j = e := by simpa using hj
    exact ⟨Equiv.refl _,eq.symm,fun i _ ne => (ne rfl).elim⟩
  obtain ⟨R,hr,top⟩ := F.exists_max_image card ⟨_,init⟩
  obtain ⟨er,get⟩ := (mem_filter.mp hr).2
  have closed (j) (hj : j ∈ insert e R) (i) (ie : i ≠ e) (lt : w i i < w i j) :
      i ∈ R := by
    by_contra ir
    obtain ⟨q,qe,step⟩ := get j hj
    have qi : q i = i := by
      by_contra ne
      exact ir (step i ie ne).1
    have larger : insert i R ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,by simp [er,ie.symm],?_⟩
      intro k hk
      by_cases ki : k = i
      · subst k
        refine ⟨(Equiv.swap e i).trans q,?_,?_⟩
        · rw [Equiv.trans_apply,Equiv.swap_apply_left,qi]
        intro t te moved
        by_cases ti : t = i
        · subst t
          exact ⟨mem_insert_self _ _,by simpa only [Equiv.trans_apply,
            Equiv.swap_apply_right,qe] using lt⟩
        rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne te ti] at moved ⊢
        obtain ⟨tr,win⟩ := step t te moved
        exact ⟨mem_insert_of_mem tr,win⟩
      have old : k ∈ insert e R := by
        rcases mem_insert.mp hk with ke|hk
        · exact mem_insert.mpr (Or.inl ke)
        exact mem_insert_of_mem ((mem_insert.mp hk).resolve_left ki)
      obtain ⟨p,pe,ok⟩ := get k old
      exact ⟨p,pe,fun t te ne => ⟨mem_insert_of_mem (ok t te ne).1,(ok t te ne).2⟩⟩
    have size := top _ larger
    rw [card_insert_of_notMem ir] at size
    omega
  obtain ⟨a,ae,ha⟩ := has
  letI : Nonempty ↥R := ⟨⟨a,closed e (mem_insert_self _ _) a ae ha⟩⟩
  have source : ∃ j : ↥R, ∀ i : ↥R, w i j ≤ w i i := by
    by_contra! all
    obtain ⟨p,weak,z,gain⟩ := finite_envy_cycle_improvement
      (fun i j : ↥R => w i j) all
    let q : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype p
    have kept (i) (ir : i ∉ R) : q i = i :=
      Equiv.Perm.ofSubtype_apply_of_not_mem p ir
    have act (i : ↥R) : q i = (p i).val :=
      Equiv.Perm.ofSubtype_apply_of_mem p i.property
    refine hn q (kept e er) ?_ ⟨z,?_,?_⟩
    · intro i _
      by_cases ir : i ∈ R
      · have eq : q i = (p ⟨i,ir⟩).val := act ⟨i,ir⟩
        rw [eq]
        exact weak ⟨i,ir⟩
      rw [kept i ir]
    · exact fun eq => er (eq ▸ z.property)
    rw [act]
    exact gain
  obtain ⟨j,no⟩ := source
  obtain ⟨q,qe,step⟩ := get j (mem_insert_of_mem j.property)
  have je : j.val ≠ e := fun eq => er (eq ▸ j.property)
  have moved : q j ≠ j.val := fun eq => je (q.injective (eq.trans qe.symm))
  refine ⟨q,by rw [qe]; exact je,?_,⟨j,je,(step j je moved).2⟩,?_⟩
  · intro i ie
    by_cases same : q i = i
    · rw [same]
    exact (step i ie same).2.le
  intro i ie
  rw [qe]
  by_contra! lt
  exact lt.not_ge (no ⟨i,closed j (mem_insert_of_mem j.property) i ie lt⟩)

end EfxRelease
set_option maxHeartbeats 1800000
open Finset EfxTwin EfxDeficit EfxRelease
namespace EfxRelease
variable {n m k : ℕ} {u : Row n m} {e z : Fin n} {X : Table n m} {D : Bag m}

def dropin (X : Table n m) (e : Fin n) (D : Bag m) :=
  fun k => if k = e then D else X k

def splitPile (X : Table n m) (e z : Fin n) (D : Bag m) : Table n m :=
  fun k => if k = z then X z ∪ (X e \ D) else dropin X e D k

lemma stock (ag : allGoods X) (ne : z ≠ e) (sub : D ⊆ X e) :
    allGoods (splitPile X e z D) := by
  classical
  let V := splitPile X e z D
  have ve : V e = D := by simp [V,splitPile,dropin,ne.symm]
  have vz : V z = X z ∪ (X e \ D) := by simp [V,splitPile]
  have keep (k) (kz : k ≠ z) (ke : k ≠ e) : V k = X k := by simp [V,splitPile,dropin,kz,ke]
  have small (k) (kz : k ≠ z) : V k ⊆ X k := by
    by_cases ke : k = e
    · subst k; rwa [ve]
    rw [keep k kz ke]
  have sep (k) (kz : k ≠ z) : Disjoint (V z) (V k) := by
    rw [vz,disjoint_union_left]
    refine ⟨(ag.1 z k kz.symm).mono_right (small k kz),?_⟩
    by_cases ke : k = e
    · subst k; rw [ve];exact sdiff_disjoint
    exact (ag.1 e k (Ne.symm ke)).mono sdiff_subset (small k kz)
  constructor
  · intro a b ab
    by_cases az : a = z
    · subst a;exact sep _ ab.symm
    by_cases bz : b = z
    · subst b;exact (sep _ az).symm
    exact (ag.1 a b ab).mono (small a az) (small b bz)
  intro g
  change ∃ k, g ∈ V k
  obtain ⟨k,gk⟩ := ag.2 g
  by_cases ke : k = e
  · subst k
    by_cases gd : g ∈ D
    · exact ⟨e,by rw [ve];exact gd⟩
    exact ⟨z,by rw [vz];exact mem_union_right _ (mem_sdiff.mpr ⟨gk,gd⟩)⟩
  by_cases kz : k = z
  · subst k;exact ⟨z,by rw [vz];exact mem_union_left _ gk⟩
  exact ⟨k,by rw [keep k kz ke];exact gk⟩

lemma relabel {V : Table n m} (ag : allGoods V) (q : Equiv.Perm (Fin n)) :
    allGoods (V ∘ q) := by
  refine ⟨fun i j ne => ag.1 _ _ (q.injective.ne ne),fun g => ?_⟩
  obtain ⟨k,gk⟩ := ag.2 g
  exact ⟨q.symm k,by simpa using gk⟩

lemma keep_old (opt : best k u e X) (q : Equiv.Perm (Fin n)) (qe : q e = e)
    (good : gains u e X (X ∘ q)) : False := by
  have off (i) (ie : i ≠ e) : q i ≠ e := fun h => ie (q.injective (h.trans qe.symm))
  apply opt.2.2 _ _ _ good
  · refine ⟨relabel opt.1.1 q,fun i ie => opt.1.2.1 _ (off i ie),?_⟩
    intro i ie j je g gj
    exact (opt.1.2.2 i ie _ (off j je) g gj).trans (good.1 i ie)
  simp only [Function.comp_apply,qe];exact opt.2.1

def improvement (u : Row n m) (e : Fin n) (X : Table n m)
    (D : Bag m) (q : Equiv.Perm (Fin n)) :=
  q e ≠ e ∧ gains u e X (dropin X e D ∘ q) ∧ cheap u e X (X (q e))

lemma release (opt : best k u e X) (win : wanted u e X D) :
    ∃ q, improvement u e X D q := by
  classical
  let W (i k : Fin n) := val u i (dropin X e D k)
  have hn (q : Equiv.Perm (Fin n)) (qe : q e = e)
      (wk : ∀ i, i ≠ e → W i i ≤ W i (q i))
      (up : ∃ i, i ≠ e ∧ W i i < W i (q i)) : False := by
    apply keep_old opt q qe
    have off (i) (ie : i ≠ e) : q i ≠ e := fun h => ie (q.injective (h.trans qe.symm))
    obtain ⟨i,ie,wi⟩ := up
    refine ⟨fun k ke => ?_,i,ie,?_⟩
    · simpa [W,dropin,ke,off k ke] using wk k ke
    simpa [W,dropin,ie,off i ie] using wi
  obtain ⟨a,ae,aw⟩ := win
  obtain ⟨q,qe,w,k,lo⟩ := release_perm e W hn ⟨a,ae,by simpa [W,dropin,ae] using aw⟩
  obtain ⟨i,ie,lt⟩ := k
  refine ⟨q,qe,⟨fun j je => ?_,i,ie,?_⟩,fun j je => ?_⟩
  · unfold W at w
    have h := w j je
    rw [show dropin X e D j = X j by simp [dropin,je]] at h
    exact h
  · unfold W at lt
    rw [show dropin X e D i = X i by simp [dropin,ie]] at lt
    exact lt
  simpa [W,dropin,qe,je] using lo j je

lemma small_release (opt : best k u e X) (sub : D ⊆ X e) (sd : D.Nonempty)
    (cl : clear u e X D) (sz : D.card + k ≤ (X e).card)
    {q : Equiv.Perm (Fin n)} (r : improvement u e X D q) :
    (X (q e)).card = 1 := by
  let Y := (splitPile X e (q e) D) ∘ q
  have eq (i) (ie : i ≠ e) : Y i = dropin X e D (q i) := by
    simp [Y,splitPile,q.injective.ne ie]
  have inc : gains u e X Y := by
    obtain ⟨i,ie,hi⟩ := r.2.1.2
    exact ⟨fun k ke => by rw [eq k ke];exact r.2.1.1 k ke,
      i,ie,by rw [eq i ie];exact hi⟩
  have oc : occupied u e Y := by
    refine ⟨relabel (stock opt.1.1 r.1 sub) q,?_,?_⟩
    · intro i ie
      rw [eq i ie,dropin]
      split
      · exact sd
      next h => exact opt.1.2.1 _ h
    intro i ie j je g gj
    rw [eq j je,dropin] at gj ⊢
    split at gj
    next h =>
      simp only [if_pos h]
      exact (cl i ie g gj).trans (inc.1 i ie)
    next h =>
      simp only [if_neg h]
      exact (opt.1.2.2 i ie _ h g gj).trans (inc.1 i ie)
  have lt : (Y e).card < k+2 := lt_of_not_ge fun ge => opt.2.2 Y oc ge inc
  have dis : Disjoint (X (q e)) (X e \ D) :=
    (opt.1.1.1 (q e) e r.1).mono_right sdiff_subset
  rw [show Y e = X (q e) ∪ (X e \ D) by simp [Y,splitPile],
      card_union_of_disjoint dis,card_sdiff_of_subset sub] at lt
  have := card_pos.mpr (opt.1.2.1 _ r.1)
  omega
end EfxRelease

open EfxRelease

theorem efx_release_singleton {n m k : ℕ} {u : EfxRelease.Row n m} {e : Fin n}
    {X : EfxRelease.Table n m} {D : Bag m} (opt : best k u e X)
    (sub : D ⊆ X e) (sd : D.Nonempty) (cl : clear u e X D)
    (sz : D.card + k ≤ (X e).card) (win : wanted u e X D) :
    ∃ q, improvement u e X D q ∧ (X (q e)).card = 1 := by
  obtain ⟨q,r⟩ := release opt win
  exact ⟨q,r,small_release opt sub sd cl sz r⟩
