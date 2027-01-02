import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_first_offer_hall

Topic: fair_division   Node: 5534792bf133

Provenance: helper lemma. OP-7, IN-4034. Steps 84 and 86, following the comparison method of OP-4191. See state/campaigns/efx_additive_exists_of_five_le/walk.md and experiment 103363.

For at most six agents with nonnegative additive real values, the depth-one start condition is equivalent to the following. Partition the goods into n disjoint seats and a nonempty pool of at most n−3 goods. For some marked seat h, any set of agents must collectively accept at least as many seats as there are agents in that set. An agent accepts a seat if she covers the pool and every deletion of every rival seat, and if her seat differs from h she must also cover all deletions of h after adding any one spare.
-/

set_option maxHeartbeats 1400000
namespace EfxReopen
open Finset EfxTwin
variable {n m : ℕ}

def Eligible (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (g : Fin m) (j : Fin n) : Prop :=
  ∀ i, i ≠ j → Pass (u i) (X i) (insert g (X j))

def Config (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m) : Prop :=
  is_partial_allocation X ∧ (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) ∧
    (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
    (∀ i, EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) ∧
    U.Nonempty ∧ U.card ≤ n - 3 ∧ ∀ g ∈ U, ∃ j, Eligible u X g j

noncomputable def choices (u : Fin n → Fin m → ℝ) (X : Fin n → Bag m) (U : Bag m)
    (h i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun j =>
    EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X j) ∧
    (∀ k, j ≠ k → Pass (u i) (X j) (X k)) ∧
    (j ≠ h → ∀ g ∈ U, Pass (u i) (X j) (insert g (X h)))

end EfxReopen
open Finset EfxTwin EfxReopen
lemma EfxReopen.insertOne {n m : ℕ} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i g, 0 ≤ u i g) {X : Fin n → Bag m} {U : Bag m}
    (cfg : Config u X U) (big : 1 < U.card) {g} (gu : g ∈ U)
    {j} (yes : Eligible u X g j)
    (rest : ∀ x ∈ U, x ≠ g → ∃ a, a ≠ j ∧ Eligible u X x a) :
    ∃ Y, Config u Y (U.erase g) := by
  classical
  obtain ⟨dis,fair,free,full,charity,_,size,_⟩ := cfg
  let Y : Fin n → Bag m := Function.update X j (insert g (X j))
  have yj : Y j = insert g (X j) := Function.update_self _ _ _
  have away (i) (ne : i ≠ j) : Y i = X i := Function.update_of_ne ne _ _
  have sub (i) : X i ⊆ Y i := by
    by_cases e : i = j
    · subst i; rw [yj]; exact subset_insert _ _
    rw [away _ e]
  have mono (i) {P Q : Bag m} (s : P ⊆ Q) :
      EfxTwin.V (u i) P ≤ EfxTwin.V (u i) Q :=
    sum_le_sum_of_subset_of_nonneg s (fun x _ _ => hu i x)
  have up (i) := mono i (sub i)
  have apart (i) (ne : i ≠ j) : Disjoint (Y j) (Y i) := by
    rw [yj,away _ ne]
    exact disjoint_insert_left.mpr ⟨disjoint_left.mp (free i) gu,dis _ _ (Ne.symm ne)⟩
  have cut := card_erase_add_one gu
  refine ⟨Y,?_,?_,?_,?_,?_,card_pos.mp (by omega),by omega,?_⟩
  · intro i k ne
    by_cases a : i = j
    · subst i; exact apart _ (Ne.symm ne)
    by_cases b : k = j
    · subst k; exact (apart _ a).symm
    rw [away _ a,away _ b]
    exact dis i k ne
  · intro i k ne x hx
    apply le_trans _ (up i)
    by_cases e : k = j
    · subst k; rw [yj] at hx ⊢; exact yes _ ne _ hx
    rw [away _ e] at hx ⊢
    exact fair _ _ ne _ hx
  · intro i
    have d := (free i).mono_left (erase_subset g U)
    by_cases e : i = j
    · subst i; rw [yj]
      exact disjoint_insert_right.mpr ⟨notMem_erase _ _,d⟩
    rw [away _ e]
    exact d
  · intro x
    by_cases e : x = g
    · subst x; exact .inr ⟨j,by rw [yj]; exact mem_insert_self _ _⟩
    rcases full x with xu|⟨i,xi⟩
    · exact .inl (mem_erase.mpr ⟨e,xu⟩)
    exact .inr ⟨i,sub i xi⟩
  · exact fun i => (mono _ (erase_subset _ _)).trans ((charity i).trans (up i))
  intro x hx
  obtain ⟨ne,xu⟩ := mem_erase.mp hx
  obtain ⟨a,aj,ok⟩ := rest x xu ne
  refine ⟨a,fun i ia => ?_⟩
  rw [away a aj]
  exact fun y hy => (ok i ia y hy).trans (up i)

open Finset EfxTwin EfxReopen

lemma EfxReopen.minimal {n m : ℕ} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i g, 0 ≤ u i g) (hn : n ≤ 6) (start : EfxDepth.Start u 1) :
    ∃ (X : Fin n → Bag m) (U : Bag m), Config u X U ∧ ∃ h, ∀ g ∈ U, Eligible u X g h := by
  classical
  obtain ⟨Z,W,dis,fair,free,full,low,ne,sz,ready⟩ := start
  let F := univ.filter fun U : Bag m => ∃ X, Config u X U
  have wm : W ∈ F := mem_filter.mpr ⟨mem_univ _,
    Z,dis,fair,free,full,low,ne,sz,EfxDepth.singleton_iff.mp ready⟩
  obtain ⟨U,um,small⟩ := F.exists_min_image card ⟨W,wm⟩
  obtain ⟨X,cfg⟩ := (mem_filter.mp um).2
  obtain ⟨nonempty,size,offers⟩ := cfg.2.2.2.2.2
  obtain ⟨g,gu⟩ := nonempty
  obtain ⟨h,gh⟩ := offers g gu
  refine ⟨X,U,cfg,h,?_⟩
  by_cases big : 1 < U.card
  · let solo (j : Fin n) := U.filter fun x => ∀ a, Eligible u X x a → a = j
    have stuck {j x} (xu : x ∈ U) (yes : Eligible u X x j) :
        ∃ y ∈ solo j, y ≠ x := by
      by_contra none
      have rest (y) (yu : y ∈ U) (yx : y ≠ x) : ∃ a, a ≠ j ∧ Eligible u X y a := by
        by_contra no
        refine none ⟨y,mem_filter.mpr ⟨yu,?_⟩,yx⟩
        intro a ok
        by_contra diff
        exact no ⟨a,diff,ok⟩
      obtain ⟨Y,t⟩ := EfxReopen.insertOne hu cfg big xu yes rest
      exact (card_erase_lt_of_mem xu).not_ge
        (small (U.erase x) (mem_filter.mpr ⟨mem_univ _,Y,t⟩))
    have two {j x} (xu : x ∈ U) (yes : Eligible u X x j) : 1 < (solo j).card := by
      obtain ⟨y,ym,_⟩ := stuck xu yes
      obtain ⟨yu,unique⟩ := mem_filter.mp ym
      obtain ⟨a,ok⟩ := offers y yu
      have yj : Eligible u X y j := unique a ok ▸ ok
      obtain ⟨z,zm,zy⟩ := stuck yu yj
      exact one_lt_card.mpr ⟨z,zm,y,ym,zy⟩
    intro x xu
    obtain ⟨j,yes⟩ := offers x xu
    suffices j = h by exact this ▸ yes
    by_contra diff
    have sep : Disjoint (solo j) (solo h) := by
      refine disjoint_left.mpr fun y yj yh => ?_
      obtain ⟨a,ok⟩ := offers y (mem_filter.mp yj).1
      exact diff (((mem_filter.mp yj).2 a ok).symm.trans ((mem_filter.mp yh).2 a ok))
    have sub (a) : solo a ⊆ U := filter_subset _ _
    have bound := card_le_card (union_subset (sub j) (sub h))
    rw [card_union_of_disjoint sep] at bound
    have tj := two xu yes
    have th := two gu gh
    omega
  intro x xu
  have eq : x = g := by
    by_contra diff
    exact big (one_lt_card.mpr ⟨x,xu,g,gu,diff⟩)
  exact eq.symm ▸ gh

open Finset EfxTwin EfxReopen

theorem efx_first_offer_hall {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (hn : n ≤ 6) :
    EfxDepth.Start u 1 ↔
    ∃ (X : Fin n → Bag m) (U : Bag m) (h : Fin n), is_partial_allocation X ∧
      (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
      U.Nonempty ∧ U.card ≤ n - 3 ∧
      ∀ S : Finset (Fin n), S.card ≤ (S.biUnion (choices u X U h)).card := by
  classical
  have entry (X : Fin n → Bag m) (U : Bag m) (h i j : Fin n) :
      j ∈ choices u X U h i ↔
      EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X j) ∧
      (∀ k, j ≠ k → Pass (u i) (X j) (X k)) ∧
      (j ≠ h → ∀ g ∈ U, Pass (u i) (X j) (insert g (X h))) := by
    simp only [choices,mem_filter,mem_univ,true_and]
  constructor
  · intro start
    obtain ⟨X,U,cfg,h,all⟩ := EfxReopen.minimal hu hn start
    obtain ⟨dis,fair,free,full,low,non,sz,_⟩ := cfg
    refine ⟨X,U,h,dis,free,full,non,sz,?_⟩
    apply (Finset.all_card_le_biUnion_card_iff_exists_injective (choices u X U h)).mpr
    refine ⟨id,Function.injective_id,fun i => (entry X U h i i).mpr ?_⟩
    exact ⟨low i,fair i,fun ne g gu => all g gu i ne⟩
  rintro ⟨X,U,h,dis,free,full,non,sz,hall⟩
  obtain ⟨f,inj,hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (choices u X U h)).mp hall
  have onto : Function.Surjective f := Finite.surjective_of_injective inj
  have ok (i) := (entry X U h i (f i)).mp (hf i)
  refine ⟨fun i => X (f i),U,fun i j ne => dis _ _ (inj.ne ne),
    fun i j ne => (ok i).2.1 _ (inj.ne ne),fun i => free (f i),?_,
    fun i => (ok i).1,non,sz,?_⟩
  · intro g
    rcases full g with gu|⟨j,gj⟩
    · exact .inl gu
    obtain ⟨i,fi⟩ := onto j
    exact .inr ⟨i,show g ∈ X (f i) by rwa [fi]⟩
  apply EfxDepth.singleton_iff.mpr
  intro g gu
  obtain ⟨a,fa⟩ := onto h
  refine ⟨a,?_⟩
  intro i ne
  rw [fa]
  exact (ok i).2.2 (fun e => ne (inj (e.trans fa.symm))) g gu
