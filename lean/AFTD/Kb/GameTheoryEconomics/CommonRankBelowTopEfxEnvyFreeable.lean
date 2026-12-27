import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfcOneIff
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare

/-!
# common_rank_below_top_efx_envy_freeable

Topic: fair_division   Node: 610edb74eee8

Provenance: original. Related work: OP-4563, IN-2947. Related to arXiv:2610.14994, Theorems 2.1, 4.4 and 5.1. Experiment 82186 tested the common ranking below each agent's maximum and all subsidizable permutations of the selected partition.

For every positive number n of agents and any natural number m of goods, let each agent have a monotone real valuation of subsets of the goods, zero on the empty set. Let r be a common natural number rank on bundles, strictly increasing under proper inclusion. Assume for every agent i and all bundles S and T that if i values S strictly below the full set of goods and r(S) ≤ r(T), then i values S at most as much as T. There exists a complete allocation A that is EF1 and envy-freeable with nonnegative subsidies. Moreover, for every permutation of the agents for which reassigning the bundles of A accordingly is envy-freeable, for every ordered pair i,j and every good g in the reassigned bundle of j, agent i values that bundle with g removed at most as much as its own reassigned bundle.
-/

set_option maxHeartbeats 1200000

namespace PersonalTop
open Finset
variable {m n : ℕ}
abbrev profile (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev ranker (m : ℕ) := Finset (Fin m) → ℕ
variable {v : profile n m} {r : ranker m} {A : Fin m → Fin n} {F : Finset (Fin n)}

def covers (v : profile n m) (A : Fin m → Fin n) (F : Finset (Fin n)) (f : Fin n → Fin n) : Prop :=
  Set.InjOn f ↑F ∧ ∀ j ∈ F, v (f j) (allocation_bundle A j) = v (f j) univ

def feasible (v : profile n m) (r : ranker m) (q : ℕ)
    (A : Fin m → Fin n) (F : Finset (Fin n)) : Prop :=
  (∃ f, covers v A F f) ∧ ∀ j ∉ F, q ≤ r (allocation_bundle A j)

def lowest (r : ranker m) (q : ℕ) (A : Fin m → Fin n) (F : Finset (Fin n)) :=
  univ.filter fun j => j ∉ F ∧ r (allocation_bundle A j) ≤ q

lemma low {j : Fin n} {q : ℕ} : j ∈ lowest r q A F ↔ j ∉ F ∧ r (allocation_bundle A j) ≤ q := by
  simp [lowest]

structure Best (v : profile n m) (r : ranker m) (q : ℕ)
    (A : Fin m → Fin n) (F : Finset (Fin n)) : Prop where
  good : feasible v r q A F
  small : ∀ j ∈ F, r (allocation_bundle A j) ≤ q
  room : F ≠ univ → (lowest r q A F).Nonempty
  best : ∀ B G, feasible v r q B G → (lowest r q A F).card ≤ (lowest r q B G).card

lemma exists_best (hn : 0 < n) (v : profile n m) (r : ranker m) (hr : StrictMono r) :
    ∃ q A F, Best v r q A F := by
  classical
  let Q := (range (r univ + 2)).filter fun q => ∃ A F, feasible v r q A F
  have init : 0 ∈ Q := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),fun _ => ⟨0,hn⟩,∅,⟨id,?_⟩,?_⟩
    · simp [covers]
    · exact fun _ _ => Nat.zero_le _
  obtain ⟨q,hq,maxq⟩ := exists_max_image Q id ⟨0,init⟩
  obtain ⟨A₀,F₀,h₀⟩ := (mem_filter.mp hq).2
  let P := univ.filter fun p : (Fin m → Fin n) × Finset (Fin n) => feasible v r q p.1 p.2
  obtain ⟨⟨A,H⟩,hA,hmin⟩ := exists_min_image P (fun p => (lowest r q p.1 p.2).card)
    ⟨(A₀,F₀),mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  have ha : feasible v r q A H := (mem_filter.mp hA).2
  let F := H.filter fun j => r (allocation_bundle A j) ≤ q
  have hf : feasible v r q A F := by
    obtain ⟨f,hf,hw⟩ := ha.1
    refine ⟨⟨f,hf.mono (show (↑F : Set (Fin n)) ⊆ ↑H from fun _ hx => (mem_filter.mp hx).1),
      fun j hj => hw j (mem_filter.mp hj).1⟩,?_⟩
    intro j hj
    by_cases x : j ∈ H
    · exact le_of_not_ge fun h => hj (mem_filter.mpr ⟨x,h⟩)
    exact ha.2 j x
  refine ⟨q,A,F,hf,fun j hj => (mem_filter.mp hj).2,?_,?_⟩
  · intro hF
    obtain ⟨j,hj⟩ : ∃ j, j ∉ F := by
      by_contra! hh
      exact hF (eq_univ_of_forall hh)
    by_contra fail
    have inc (k : Fin n) (hk : k ∉ F) : q+1 ≤ r (allocation_bundle A k) :=
      Nat.lt_of_not_ge fun h => fail ⟨k,low.mpr ⟨hk,h⟩⟩
    have bound := (inc j hj).trans (hr.monotone (subset_univ _))
    have x : q+1 ∈ Q := mem_filter.mpr ⟨mem_range.mpr (by omega), A,F,hf.1,inc⟩
    exact (Nat.not_succ_le_self q) (maxq _ x)
  · intro B G hg
    have sub : lowest r q A F ⊆ lowest r q A H := by
      intro j hj
      obtain ⟨hn,hb⟩ := low.mp hj
      exact low.mpr ⟨fun x => hn (mem_filter.mpr ⟨x,hb⟩),hb⟩
    exact (card_le_card sub).trans (hmin (B,G) (mem_filter.mpr ⟨mem_univ _,hg⟩))

lemma transfer (A : Fin m → Fin n) (j k : Fin n) (g : Fin m)
    (hg : g ∈ allocation_bundle A j) (d : j ≠ k) :
    ∃ B : Fin m → Fin n,
      allocation_bundle B j = (allocation_bundle A j).erase g ∧
      allocation_bundle B k = insert g (allocation_bundle A k) ∧
      ∀ l, l ≠ j → l ≠ k → allocation_bundle B l = allocation_bundle A l := by
  have a : A g = j := (mem_filter.mp hg).2
  refine ⟨Function.update A g k,?_,?_,?_⟩
  · ext x
    by_cases h : x = g <;> simp [allocation_bundle,h,d.symm]
  · ext x
    by_cases h : x = g <;> simp [allocation_bundle,h]
  · intro l lj lk
    ext x
    by_cases h : x = g <;> simp [allocation_bundle,h,a,lj.symm,lk.symm]

variable {q : ℕ}

lemma improved (best : Best v r q A F) (hr : StrictMono r)
    {j k : Fin n} {g : Fin m} (hg : g ∈ allocation_bundle A j) (hk : k ∈ lowest r q A F)
    (d : j ≠ k) {G : Finset (Fin n)} (hFG : F ⊆ G)
    (new : ∀ B, allocation_bundle B j = (allocation_bundle A j).erase g →
      (∀ l, l ≠ j → l ≠ k → allocation_bundle B l = allocation_bundle A l) →
      (∃ f, covers v B G f) ∧ (j ∈ G ∨ q < r (allocation_bundle B j))) : False := by
  obtain ⟨B,bj,bk,bo⟩ := transfer A j k g hg d
  obtain ⟨matchB,donor⟩ := new B bj bo
  have fresh : g ∉ allocation_bundle A k := fun h => d ((mem_filter.mp hg).2.symm.trans (mem_filter.mp h).2)
  have high : q < r (allocation_bundle B k) := by
    rw [bk]
    exact lt_of_le_of_lt (best.good.2 k (low.mp hk).1) (hr (ssubset_insert fresh))
  have work : feasible v r q B G := by
    refine ⟨matchB,?_⟩
    intro l hl
    by_cases lj : l = j
    · subst l; exact (donor.resolve_left hl).le
    by_cases lk : l = k
    · subst l; exact high.le
    rw [bo l lj lk]
    exact best.good.2 l (fun x => hl (hFG x))
  have sub : lowest r q B G ⊂ lowest r q A F := by
    refine ⟨?_,fun h => (not_le_of_gt high) (low.mp (h hk)).2⟩
    intro l hl
    obtain ⟨hn,hb⟩ := low.mp hl
    have lj : l ≠ j := by
      rintro rfl
      exact not_le_of_gt (donor.resolve_left hn) hb
    have lk : l ≠ k := by rintro rfl; exact not_le_of_gt high hb
    rw [bo l lj lk] at hb
    exact low.mpr ⟨fun x => hn (hFG x),hb⟩
  exact (not_lt_of_ge (best.best B G work)) (card_lt_card sub)

lemma erase_rank (best : Best v r q A F) (hr : StrictMono r) (room : F ≠ univ)
    (j : Fin n) (g : Fin m) (hg : g ∈ allocation_bundle A j) :
    r ((allocation_bundle A j).erase g) ≤ q := by
  by_contra! h
  obtain ⟨k,hk⟩ := best.room room
  have large := lt_of_lt_of_le h (hr.monotone (erase_subset _ _))
  have d : j ≠ k := fun e => (not_le_of_gt large) (low.mp (e.symm ▸ hk : j ∈ lowest r q A F)).2
  have out : j ∉ F := fun hj => (not_le_of_gt large) (best.small j hj)
  apply improved best hr hg hk d (Subset.refl F)
  intro B bj bo
  obtain ⟨f,hf,hw⟩ := best.good.1
  refine ⟨⟨f,hf,?_⟩,Or.inr (by rw [bj]; exact h)⟩
  intro l hl
  rw [bo l (fun e => out (e ▸ hl)) (fun e => (low.mp hk).1 (e ▸ hl))]
  exact hw l hl

lemma extend {j i : Fin n} {f : Fin n → Fin n} (cf : covers v A F f)
    (miss : ∀ l ∈ F, f l ≠ i) {B : Fin m → Fin n}
    (hj : v i (allocation_bundle B j) = v i univ)
    (old : ∀ l ∈ F, l ≠ j → allocation_bundle B l = allocation_bundle A l) :
    ∃ e, covers v B (insert j F) e := by
  let e := fun l => if l = j then i else f l
  refine ⟨e,?_,?_⟩
  · intro a ha b hb he
    have a' : a = j ∨ a ∈ F := mem_insert.mp ha
    have b' : b = j ∨ b ∈ F := mem_insert.mp hb
    by_cases x : a = j <;> by_cases y : b = j <;> simp only [e,x,y,if_true,if_false] at he
    · exact x.trans y.symm
    · exact (miss b (b'.resolve_left y) he.symm).elim
    · exact (miss a (a'.resolve_left x) he).elim
    · exact cf.1 (a'.resolve_left x) (b'.resolve_left y) he
  · intro l hl
    by_cases x : l = j
    · subst l; simpa [e] using hj
    have h := (mem_insert.mp hl).resolve_left x
    simpa [e,x,old l h x] using cf.2 l h

lemma erase_top (best : Best v r q A F) (hr : StrictMono r) (room : F ≠ univ)
    (monoV : ∀ i, is_monotone_valuation (v i)) {i : Fin n} {f : Fin n → Fin n}
    (cf : covers v A F f) (miss : ∀ l ∈ F, f l ≠ i)
    (j : Fin n) (g : Fin m) (hg : g ∈ allocation_bundle A j) :
    v i ((allocation_bundle A j).erase g) < v i univ := by
  by_contra! h
  obtain ⟨k,hk⟩ := best.room room
  have M := (monoV i).2
  by_cases d : j = k
  · subst j
    have acc : v i (allocation_bundle A k) = v i univ :=
      le_antisymm (M _ _ (subset_univ _)) (h.trans (M _ _ (erase_subset _ _)))
    have hG : feasible v r q A (insert k F) :=
      ⟨extend cf miss acc (fun _ _ _ => rfl), fun l hl =>
        best.good.2 l (fun x => hl (mem_insert_of_mem x))⟩
    have sub : lowest r q A (insert k F) ⊂ lowest r q A F := by
      refine ⟨?_,fun w => (low.mp (w hk)).1 (mem_insert_self _ _)⟩
      intro l hl
      obtain ⟨e,b⟩ := low.mp hl
      exact low.mpr ⟨fun x => e (mem_insert_of_mem x),b⟩
    exact (not_lt_of_ge (best.best _ _ hG)) (card_lt_card sub)
  apply improved best hr hg hk d (subset_insert j F)
  intro B bj bo
  refine ⟨extend cf miss ?_ ?_, Or.inl (mem_insert_self _ _)⟩
  · rw [bj]
    exact le_antisymm (M _ _ (subset_univ _)) h
  · exact fun l hl e => bo l e (fun x => (low.mp hk).1 (x ▸ hl))

lemma reassign (A : Fin m → Fin n) (v : profile n m) :
    ∃ (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) ∧
      ∀ i j, v i (allocation_bundle A (π j)) + p j ≤ v i (allocation_bundle A (π i)) + p i := by
  classical
  let w := fun i j => v i (allocation_bundle A j)
  let W := fun d : Fin n → Fin n => ∑ i, w i (d i)
  obtain ⟨d,_,hd⟩ := exists_max_image univ W ⟨id,mem_univ _⟩
  obtain ⟨π,p,hp,he⟩ := (subsidy_iff_duplicate_welfare w (W d - W id)).mpr (by
    intro _ _ e _
    refine ⟨Equiv.refl _,?_⟩
    change W e ≤ W id + (W d - W id)
    linarith only [hd e (mem_univ _)])
  exact ⟨π,p,fun i => (hp i).1,he⟩

lemma payments (best : Best v r q A F) (monoV : ∀ i, is_monotone_valuation (v i))
    (rankV : ∀ i S T, v i S < v i univ → r S ≤ r T → v i S ≤ v i T)
    (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (he : ∀ i j, v i (allocation_bundle A (π j)) + p j ≤ v i (allocation_bundle A (π i)) + p i)
    (i : Fin n) (hi : v i (allocation_bundle A (π i)) < v i univ) :
    ∃ b, π b ∉ F ∧ p i ≤ p b ∧ ∃ f, covers v A F f ∧ ∀ j ∈ F, f j ≠ i := by
  classical
  let L := univ.filter fun z => v z (allocation_bundle A (π z)) < v z univ
  have memL (z : Fin n) : z ∈ L ↔ v z (allocation_bundle A (π z)) < v z univ := by simp [L]
  obtain ⟨a,ha,opt⟩ := exists_max_image L p ⟨i,(memL i).mpr hi⟩
  obtain ⟨f,cf⟩ := best.good.1
  have high (j) (hj : j ∈ F) (h : p a ≤ p (π.symm j)) :
      p a ≤ p (f j) ∧ f j ∉ L := by
    have x := he (f j) (π.symm j)
    rw [π.apply_symm_apply,cf.2 j hj] at x
    have y := (monoV (f j)).2 (allocation_bundle A (π (f j))) _ (subset_univ _)
    refine ⟨by linarith only [x,y,h],?_⟩
    intro u
    linarith only [x,h,opt _ u,(memL _).mp u]
  have room : ∃ b, π b ∉ F ∧ p a ≤ p b := by
    by_contra! no
    let X := univ.filter fun b => p a ≤ p b
    have ax : a ∈ X := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    have inc {b : Fin n} (hb : b ∈ X) : π b ∈ F :=
      Classical.byContradiction fun h => (not_le_of_gt (no b h)) (mem_filter.mp hb).2
    have inj : Set.InjOn (fun b => f (π b)) ↑X :=
      fun _ hu _ hv h => π.injective (cf.1 (inc hu) (inc hv) h)
    have sub : X.image (fun b => f (π b)) ⊆ X.erase a := by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨ge,out⟩ := high _ (inc hb) (by simpa using (mem_filter.mp hb).2)
      exact mem_erase.mpr ⟨fun eq => out (eq.symm ▸ ha),mem_filter.mpr ⟨mem_univ _,ge⟩⟩
    have le := card_le_card sub
    rw [card_image_of_injOn inj] at le
    exact not_le_of_gt (card_erase_lt_of_mem ax) le
  obtain ⟨b,hb,ab⟩ := room
  have small (j) (hj : j ∈ F) (h : ¬p a ≤ p (π.symm j)) :
      v (π.symm j) (allocation_bundle A j) = v (π.symm j) univ ∧ π.symm j ∉ L := by
    have eq : v (π.symm j) (allocation_bundle A j) = v (π.symm j) univ := by
      refine le_antisymm ((monoV _).2 _ _ (subset_univ _)) (le_of_not_gt fun x => ?_)
      have e := he (π.symm j) b
      rw [π.apply_symm_apply] at e
      have y := rankV _ _ _ x ((best.small j hj).trans (best.good.2 _ hb))
      linarith only [e,y,ab,h]
    refine ⟨eq,fun t => ?_⟩
    have x := (memL _).mp t
    rw [π.apply_symm_apply,eq] at x
    exact lt_irrefl _ x
  let f' := fun j => if p a ≤ p (π.symm j) then f j else π.symm j
  refine ⟨b,hb,(opt i ((memL i).mpr hi)).trans ab,f',⟨?_,?_⟩,?_⟩
  · intro j hj k hk h
    unfold f' at h
    split at h <;> rename_i x <;> split at h <;> rename_i y
    · exact cf.1 hj hk h
    · exact (y (h ▸ (high j hj x).1)).elim
    · exact (x (h.symm ▸ (high k hk y).1)).elim
    · exact π.symm.injective h
  · intro j hj
    unfold f'
    split
    · exact cf.2 j hj
    · rename_i h; exact (small j hj h).1
  · intro j hj h
    have out : f' j ∉ L := by
      unfold f'
      split
      · rename_i x; exact (high j hj x).2
      · rename_i x; exact (small j hj x).2
    exact out (h.symm ▸ (memL i).mpr hi)

lemma safe (best : Best v r q A F) (hr : StrictMono r)
    (monoV : ∀ i, is_monotone_valuation (v i))
    (rankV : ∀ i S T, v i S < v i univ → r S ≤ r T → v i S ≤ v i T)
    (π : Equiv.Perm (Fin n)) (p : Fin n → ℝ)
    (he : ∀ i j, v i (allocation_bundle A (π j)) + p j ≤ v i (allocation_bundle A (π i)) + p i)
    (i j : Fin n) (g : Fin m) (hg : g ∈ allocation_bundle A j) :
    v i ((allocation_bundle A j).erase g) ≤ v i (allocation_bundle A (π i)) := by
  by_cases hi : v i (allocation_bundle A (π i)) < v i univ
  · obtain ⟨b,hb,ib,f,cf,miss⟩ := payments best monoV rankV π p he i hi
    have room : F ≠ univ := fun e => hb (e.symm ▸ mem_univ _)
    have x := erase_top best hr room monoV cf miss j g hg
    have h := rankV i _ _ x ((erase_rank best hr room j g hg).trans (best.good.2 _ hb))
    linarith only [h,he i b,ib]
  exact ((monoV i).2 _ _ (subset_univ _)).trans (le_of_not_gt hi)

end PersonalTop

theorem common_rank_below_top_efx_envy_freeable {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ) (r : Finset (Fin m) → ℕ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (hr : StrictMono r)
    (h : ∀ i S T, v i S < v i Finset.univ → r S ≤ r T → v i S ≤ v i T) :
    ∃ A : Fin m → Fin n, allocation_is_efc 1 v A ∧ allocation_is_envy_freeable v A ∧
      ∀ σ : Equiv.Perm (Fin n), allocation_is_envy_freeable v (σ ∘ A) →
        ∀ i j, ∀ g ∈ allocation_bundle (σ ∘ A) j,
          v i ((allocation_bundle (σ ∘ A) j).erase g) ≤ v i (allocation_bundle (σ ∘ A) i) := by
  obtain ⟨q,A,F,best⟩ := PersonalTop.exists_best hn v r hr
  obtain ⟨π,p,nn,he⟩ := PersonalTop.reassign A v
  let B := π.symm ∘ A
  have fiber (i) : allocation_bundle B i = allocation_bundle A (π i) := by
    ext g
    simp [B,allocation_bundle,Equiv.symm_apply_eq]
  have paid : allocation_is_envy_freeable v B := by
    refine ⟨p,nn,fun i j => ?_⟩
    rw [fiber,fiber]
    exact he i j
  refine ⟨B,(allocation_is_efc_one_iff v B).mpr ?_,paid,?_⟩
  · intro i j
    rcases (allocation_bundle B j).eq_empty_or_nonempty with e|⟨g,hg⟩
    · left
      rw [e]
      exact (hv i).2.2 _ _ (Finset.empty_subset _)
    right
    refine ⟨g,hg,?_⟩
    rw [fiber] at hg
    rw [fiber,fiber]
    exact PersonalTop.safe best hr (fun i => (hv i).2) h π p he i (π j) g hg
  · rintro σ ⟨s,_,hs⟩
    let τ := σ.symm.trans π
    have fiber2 (i) : allocation_bundle (σ ∘ B) i = allocation_bundle A (τ i) := by
      change allocation_bundle (σ ∘ B) i = allocation_bundle A (π (σ.symm i))
      rw [← fiber]
      ext g
      simp [allocation_bundle,Equiv.eq_symm_apply]
    simp only [fiber2] at hs ⊢
    exact fun i j g hg => PersonalTop.safe best hr (fun i => (hv i).2) h τ s hs i (τ j) g hg
