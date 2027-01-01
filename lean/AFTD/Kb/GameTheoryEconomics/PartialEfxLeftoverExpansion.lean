import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.SubsidyIffDuplicateWelfare

/-!
# partial_efx_leftover_expansion

Topic: fair_division   Node: cb538d1d5dea

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Refines partial_efx_envy_freeable_few_leftovers by a disjoint comparison parameter, positivity and strict expansion for all subsets of leftovers. Experiments 97600 and 97619. Compare arXiv:1907.04596 and arXiv:2507.16209.

For a positive number n of agents with normalized monotone real valuations of m goods, let d count the agents who strictly prefer the complement of some positively valued set to that set. There exist disjoint bundles and nonnegative subsidies eliminating envy. Before payments, no agent envies the unassigned pool or any bundle after any one good is removed. For every permutation assigning the bundles to agents, replacing the bundle assigned to any one agent by a copy of any original bundle with any one of its goods removed gives total value at most that of the original allocation. The number of unassigned goods is at most the minimum of m minus n and d minus one, with both differences floored at zero. If the pool is nonempty every agent receives strictly positive value. For each nonempty subset R of the pool, the number of agents i satisfying both of the following conditions is strictly larger than |R|. Agent i receives a subsidy at least as large as every other subsidy. There exist a good g in R and another agent j such that i values the union of j’s bundle and {g} strictly above i’s own bundle. Both comparisons of bundle values here and in the EFX and replacement tests ignore payments.
-/

set_option maxHeartbeats 1500000
namespace ThinMarket
open Finset Charity
variable {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)

lemma dual (hn : 0 < n)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (C : Fin n → Finset (Fin m)) :
    ∃ (π : Equiv.Perm (Fin n)) (w q : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i j, v i (C j) ≤ w i + q j) ∧
      (∀ i, v i (C (π i)) = w i + q (π i)) := by
  classical
  let a := fun i j => v i (C j)
  let W := fun d : Fin n → Fin n => ∑ i, a i (d i)
  obtain ⟨d, _, hd⟩ := exists_max_image univ W ⟨id, mem_univ _⟩
  obtain ⟨π, p, _, he⟩ := (subsidy_iff_duplicate_welfare a (W d - W id)).mpr (by
    intro _ _ e _
    refine ⟨Equiv.refl _, ?_⟩
    change W e ≤ W id + (W d - W id)
    linarith only [hd e (mem_univ _)])
  obtain ⟨k, _, hk⟩ := exists_max_image univ p ⟨⟨0, hn⟩, mem_univ _⟩
  refine ⟨π, fun i => a i (π i) + p i - p k, fun j => p k - p (π.symm j),
    ?_, fun j => sub_nonneg.mpr (hk _ (mem_univ _)), ?_, ?_⟩
  · intro i
    have h : 0 ≤ a i (π k) :=
      (hv i).2.1.trans ((hv i).2.2 _ _ (empty_subset _))
    exact sub_nonneg.mpr ((le_add_of_nonneg_left h).trans (he i k))
  · intro i j
    have h := he i (π.symm j)
    rw [π.apply_symm_apply] at h
    change a i j ≤ a i (π i) + p i - p k + (p k - p (π.symm j))
    linarith only [h]
  · intro i
    change a i (π i) = a i (π i) + p i - p k + (p k - p (π.symm (π i)))
    rw [π.symm_apply_apply]
    ring

end ThinMarket

namespace ThinMarket
open Finset Charity
variable {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
  (B : Fin n → Finset (Fin m)) (u : Fin n → ℝ)

lemma tightOfSum (x y : Fin n → ℝ) (le : ∀ i, x i ≤ y i)
    (rev : (∑ i, y i) ≤ ∑ i, x i) : ∀ i, x i = y i := by
  intro i
  by_contra ne
  exact (sum_lt_sum (fun j _ => le j)
    ⟨i,mem_univ _,lt_of_le_of_ne (le i) ne⟩).not_ge rev

lemma lift (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (good : OK v B u) (opt : Best v B)
    (esc : ∀ S : Finset (Fin n), S.Nonempty → (∀ j ∈ S, ¬ v j (B j) = u j) →
      ∃ j ∈ S, ∃ i, i ∉ S ∧ v i (B j) = u i + (v j (B j) - u j))
    (C : Fin n → Finset (Fin m)) (apart : Apart C)
    (inc : ∀ j, v j (B j) ≤ v j (C j))
    (old : ∀ j, C j = B j ∨ v j (B j) = 0)
    (safe : ∀ i j, ∀ g ∈ C j, v i ((C j).erase g) ≤ u i) :
    used C ≤ used B ∧ ∀ i j, v i (C j) ≤ u i + (v j (B j) - u j) := by
  classical
  obtain ⟨π,w,q,wn,qn,slack,exactly⟩ := dual v hn hv C
  let t := fun i => max (u i) (w i)
  let p := fun j => q j - (t j - w j)
  have ut (i) : u i ≤ t i := le_max_left _ _
  have wt (i) : w i ≤ t i := le_max_right _ _
  have move (j) (h : w j < u j) : C j = B j ∧ v j (B j) - u j ≤ p j := by
    have e := (old j).resolve_right (fun eq => h.not_ge ((good.2.1 j).trans (eq.le.trans (wn j))))
    have s := slack j j
    rw [e] at s
    unfold p t
    rw [max_eq_left h.le]
    exact ⟨e,by linarith only [s]⟩
  have pn (j) : 0 ≤ p j := by
    rcases lt_or_ge (w j) (u j) with h|h
    · exact (sub_nonneg.mpr (good.2.1 j)).trans (move j h).2
    simpa only [p,t,max_eq_right h,sub_self,sub_zero] using qn j
  have ub (i j) : v i (C j) ≤ t i + p j := by
    rcases lt_or_ge (w j) (u j) with h|h
    · rw [(move j h).1]
      exact (good.2.2.1 i j).trans (add_le_add (ut i) (move j h).2)
    have e : p j = q j := by simp only [p,t,max_eq_right h,sub_self,sub_zero]
    rw [e]
    exact (slack i j).trans (add_le_add (wt i) le_rfl)
  let D := fun i => C (π i)
  have total : (∑ i, t i) + ∑ j, p j = welfare v D := by
    unfold welfare D p
    simp only [exactly,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp π q]
    ring
  have eq : ∀ i, v i (C (π i)) = t i + p (π i) := by
    refine tightOfSum _ _ (fun i => ub i (π i)) ?_
    rw [sum_add_distrib,Equiv.sum_comp π p,total]
    exact le_rfl
  have dc : Apart D := fun i j ne => apart _ _ (π.injective.ne ne)
  have ok : OK v D t := by
    refine ⟨fun i => (good.1 i).trans (ut i),?_,?_,fun i j g h =>
      (safe i (π j) g h).trans (ut i)⟩
    · intro i
      unfold D
      rw [eq]
      exact le_add_of_nonneg_right (pn _)
    · intro i j
      unfold D
      rw [eq j,add_sub_cancel_left]
      exact ub i _
  obtain ⟨best,many⟩ := opt D dc ⟨t,ok⟩
  have cover (i) : v i (B i) ≤ t i + p i := (inc i).trans (ub i i)
  have pay : ∀ i, v i (B i) = t i + p i := by
    refine tightOfSum _ _ cover ?_
    rw [sum_add_distrib,total]
    exact best
  have same : welfare v D = welfare v B := by
    rw [← total,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (pay i).symm)
  have no (a) : t a = u a := by
    refine le_antisymm (le_of_not_gt ?_) (ut a)
    intro high
    let S := univ.filter fun i => u i < t i
    have pos (j) (h : j ∈ S) : ¬ v j (B j) = u j := by
      have hj : u j < t j := (mem_filter.mp h).2
      have z : t j ≤ v j (B j) := by rw [pay j]; exact le_add_of_nonneg_right (pn j)
      exact (hj.trans_le z).ne'
    obtain ⟨j,hj,i,hi,tight⟩ := esc S ⟨a,mem_filter.mpr ⟨mem_univ _,high⟩⟩ pos
    have highj : u j < t j := (mem_filter.mp hj).2
    have low : t i ≤ u i := le_of_not_gt fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
    rcases old j with e|e
    · have s := ub i j
      rw [e] at s
      linarith only [s,low,highj,pay j,tight]
    · linarith only [e,pay j,pn j,highj,good.1 j]
  refine ⟨?_,?_⟩
  · have h := many same
    unfold used D at h
    rwa [Equiv.sum_comp π (fun j => (C j).card)] at h
  · intro i j
    rw [pay j,no j,add_sub_cancel_left,← no i]
    exact ub i j

end ThinMarket

namespace ThinMarket
open Finset Charity
variable {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
  (B : Fin n → Finset (Fin m)) (u : Fin n → ℝ)

lemma positive (hn : 0 < n) (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (d : Apart B) (good : OK v B u) (opt : Best v B)
    (esc : ∀ S : Finset (Fin n), S.Nonempty → (∀ j ∈ S, ¬ v j (B j) = u j) →
      ∃ j ∈ S, ∃ i, i ∉ S ∧ v i (B j) = u i + (v j (B j) - u j))
    (hp : (pool B).Nonempty) (j : Fin n) : 0 < v j (B j) := by
  classical
  by_contra! bad
  have zero := le_antisymm bad ((good.1 j).trans (good.2.1 j))
  obtain ⟨g,hg⟩ := hp
  let Y := insert g (B j)
  have step (S : Finset (Fin m)) (sub : S ⊆ Y)
      (low : ∀ i, ∀ a ∈ S, v i (S.erase a) ≤ u i) :
      S.card ≤ (B j).card ∧ ∀ i, v i S ≤ u i := by
    let C := Function.update B j S
    have cj : C j = S := Function.update_self _ _ _
    have same (a) (ne : a ≠ j) : C a = B a := Function.update_of_ne ne _ _
    have sep (a) (ne : a ≠ j) : Disjoint S (B a) := by
      apply Disjoint.mono_left sub
      exact disjoint_insert_left.mpr
        ⟨fun h => disjoint_left.mp (apart_pool B a) hg h,d j a ne.symm⟩
    have apart : Apart C := by
      intro a b ne
      by_cases aj : a = j
      · subst a
        rw [cj,same b ne.symm]
        exact sep b ne.symm
      rw [same a aj]
      by_cases bj : b = j
      · subst b
        rw [cj]
        exact (sep a aj).symm
      rw [same b bj]
      exact d a b ne
    have inc (a) : v a (B a) ≤ v a (C a) := by
      by_cases e : a = j
      · subst a
        rw [zero]
        exact (hv j).2.1.trans ((hv j).2.2 _ _ (empty_subset _))
      rw [same a e]
    have old (a) : C a = B a ∨ v a (B a) = 0 := by
      by_cases e : a = j
      · exact Or.inr (e.symm ▸ zero)
      exact Or.inl (same a e)
    have safe (i a) : ∀ x ∈ C a, v i ((C a).erase x) ≤ u i := by
      by_cases e : a = j
      · rw [e,cj]
        exact low i
      rw [same a e]
      exact good.2.2.2 i a
    obtain ⟨size,score⟩ := lift v B u hn hv good opt esc C apart inc old safe
    constructor
    · by_contra! big
      have bigger : used B < used C := by
        have le (a) (_ : a ∈ univ) : (B a).card ≤ (C a).card := by
          by_cases e : a = j
          · rw [e,cj]
            exact big.le
          rw [same a e]
        exact sum_lt_sum le ⟨j,mem_univ _,by rwa [cj]⟩
      exact bigger.not_ge size
    · intro i
      have h := score i j
      rw [cj,zero] at h
      linarith only [h,good.1 j]
  by_cases high : ∃ i, u i < v i Y
  · obtain ⟨S,hs,a,bid,pos⟩ := carve v u hn Y high
    exact pos.not_ge ((step S hs bid.2).2 a)
  push Not at high
  have le := (step Y (Subset.refl _) fun i a _ =>
    ((hv i).2.2 _ _ (erase_subset _ _)).trans (high i)).1
  have miss : g ∉ B j := fun h => disjoint_left.mp (apart_pool B j) hg h
  exact (card_lt_card (ssubset_insert miss)).not_ge le

end ThinMarket

namespace ThinMarket
open Finset Charity

variable {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ)
    (B : Fin n → Finset (Fin m)) (u : Fin n → ℝ)

def live (R : Finset (Fin m)) (i : Fin n) : Prop :=
  ∃ g ∈ R, ∃ j, i ≠ j ∧ u i < v i (insert g (B j))

lemma blockedThin (P : Fin n → Prop)
    (reach : ∀ i j, i ≠ j → u i < v i (B j) → P i) (hn : 0 < n)
    (d : Apart B) (good : OK v B u) (opt : Best v B)
    (r : Fin n → ℕ)
    (down : ∀ j, ¬ v j (B j) = u j →
      ∃ i, v i (B j) = u i + (v j (B j) - u j) ∧ r i < r j)
    (T : Fin n → Finset (Fin m)) (a : Fin n → Fin n)
    (target : ∀ j, P (a j))
    (offers : ∀ j, v j (B j) = u j → P j → Bid v u (T j) (a j) ∧
      (u (a j) < v (a j) (T j) ∨
        (u (a j) = v (a j) (T j) ∧ (B j).card < (T j).card)))
    (ab : ∀ j k, j ≠ k → Disjoint (T j) (B k))
    (aa : ∀ j k, j ≠ k → a j ≠ a k → Disjoint (T j) (T k)) : False := by
  classical
  let z := fun j => v j (B j) = u j
  have step (j : Fin n) : ∃ i, (z j → i = a j) ∧
      (¬ z j → v i (B j) = u i + (v j (B j) - u j) ∧ r i < r j) := by
    by_cases e : z j
    · exact ⟨a j,fun _ => rfl,fun ne => (ne e).elim⟩
    obtain ⟨i,h⟩ := down j e
    exact ⟨i,fun h => (e h).elim,fun _ => h⟩
  choose f fs fd using step
  have rangeOpen (j : Fin n) : P (f j) := by
    by_cases e : z j
    · rw [fs j e]
      exact target j
    have pos : u j < v j (B j) := lt_of_le_of_ne (good.2.1 j) (Ne.symm e)
    have tight := (fd j e).1
    have high : u (f j) < v (f j) (B j) := by
      rw [tight]
      exact lt_add_of_pos_right _ (sub_pos.mpr pos)
    exact reach _ _ (fun eq => (fd j e).2.ne (congrArg r eq)) high
  obtain ⟨s,π,⟨b,hb,zb⟩,hit,miss⟩ := Charity.rotate hn z r f (fun j h => (fd j h).2)
  have onCycle (j : Fin n) (hj : j ∈ s) : P j := by
    have prev : π.symm j ∈ s := by
      by_contra h
      have fixed := miss (π.symm j) h
      rw [π.apply_symm_apply] at fixed
      exact h (fixed ▸ hj)
    have edge := hit (π.symm j) prev
    rw [π.apply_symm_apply] at edge
    exact edge.symm ▸ rangeOpen (π.symm j)
  let active := fun j => j ∈ s ∧ z j
  let D := fun j => if active j then T j else B j
  let C := fun i => D (π.symm i)
  have ce (j) : C (π j) = D j := by simp [C]
  have ac (j) (hj : active j) : π j = a j := (hit j hj.1).trans (fs j hj.2)
  have dc : Apart C := by
    intro i k ne
    obtain ⟨x,rfl⟩ := π.surjective i
    obtain ⟨y,rfl⟩ := π.surjective k
    have xy : x ≠ y := fun e => ne (congrArg π e)
    rw [ce,ce]
    unfold D
    split <;> split
    · rename_i hx hy
      exact aa x y xy (by rwa [← ac x hx,← ac y hy])
    · exact ab x y xy
    · exact (ab y x (Ne.symm xy)).symm
    · exact d x y xy
  let p := fun j => v j (B j) - u j
  let q := fun j => v (π j) (D j) - u (π j)
  have localOK (j) : Bid v u (D j) (π j) ∧ p j ≤ q j ∧
      (q j = p j → (B j).card ≤ (D j).card ∧ (active j → (B j).card < (D j).card)) := by
    by_cases onj : active j
    · have e : D j = T j := if_pos onj
      have o := offers j onj.2 (onCycle j onj.1)
      have pj : p j = 0 := sub_eq_zero.mpr onj.2
      unfold q
      rw [e,ac j onj,pj]
      refine ⟨o.1,?_,?_⟩
      · rcases o.2 with h|h
        · exact sub_nonneg.mpr h.le
        exact sub_nonneg.mpr h.1.le
      · intro eq
        rcases o.2 with h|h
        · exact ((sub_pos.mpr h).ne' eq).elim
        exact ⟨h.2.le,fun _ => h.2⟩
    · have e : D j = B j := if_neg onj
      have same : q j = p j := by
        unfold q p
        rw [e]
        by_cases js : j ∈ s
        · rw [hit j js,(fd j (fun hj => onj ⟨js,hj⟩)).1]
          ring
        rw [miss j js]
      refine ⟨⟨?_,?_⟩,same.ge,fun _ => ⟨by rw [e],fun h => (onj h).elim⟩⟩
      · intro i
        change v i (D j) ≤ u i + q j
        rw [same,e]
        exact good.2.2.1 i j
      · rw [e]; exact fun i => good.2.2.2 i j
  have ok : OK v C u := by
    refine ⟨good.1,?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := π.surjective i
      rw [ce]
      exact sub_nonneg.mp ((sub_nonneg.mpr (good.2.1 j)).trans (localOK j).2.1)
    · intro i k
      obtain ⟨j,rfl⟩ := π.surjective k
      rw [ce]
      exact (localOK j).1.1 i
    · intro i k
      obtain ⟨j,rfl⟩ := π.surjective k
      rw [ce]
      exact (localOK j).1.2 i
  obtain ⟨le,card⟩ := opt C dc ⟨u,ok⟩
  have price : ∑ j, q j = ∑ j, p j := by
    apply le_antisymm _ (sum_le_sum fun j _ => (localOK j).2.1)
    have h := Equiv.sum_comp π (fun i => v i (C i))
    simp only [ce] at h
    unfold p q
    rw [sum_sub_distrib,sum_sub_distrib,h,Equiv.sum_comp π u]
    exact sub_le_sub le le_rfl
  have eq (j) : q j = p j := by
    by_contra ne
    have lt : ∑ k, p k < ∑ k, q k :=
      sum_lt_sum (fun k _ => (localOK k).2.1)
        ⟨j,mem_univ _,lt_of_le_of_ne (localOK j).2.1 (Ne.symm ne)⟩
    exact lt.ne price.symm
  have same : welfare v C = welfare v B := by
    have h := Equiv.sum_comp π (fun i => v i (C i))
    simp only [ce] at h
    unfold p q at price
    rw [sum_sub_distrib,sum_sub_distrib,h,Equiv.sum_comp π u] at price
    exact sub_left_inj.mp price
  have bigger : used B < used C := by
    unfold used
    rw [← Equiv.sum_comp π (fun i => (C i).card)]
    simp only [ce]
    exact sum_lt_sum (fun j _ => ((localOK j).2.2 (eq j)).1)
      ⟨b,mem_univ _,((localOK b).2.2 (eq b)).2 ⟨hb,zb⟩⟩
  exact bigger.not_ge (card same)

open scoped Classical in
lemma grow (hn : 0 < n)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (d : Apart B) (good : OK v B u) (opt : Best v B)
    (esc : ∀ S : Finset (Fin n), S.Nonempty →
      (∀ j ∈ S, ¬ v j (B j) = u j) →
      ∃ j ∈ S, ∃ i, i ∉ S ∧ v i (B j) = u i + (v j (B j) - u j))
    (R : Finset (Fin m)) (subR : R ⊆ pool B) (hp : R.Nonempty)
    (P : Fin n → Prop) [DecidablePred P] (a₀ : Fin n) (ha₀ : P a₀)
    (incl : ∀ i, live v B u R i → P i) :
    R.card < (univ.filter fun i => v i (B i) = u i ∧ P i).card := by
  classical
  have reach (i j) (ne : i ≠ j) (high : u i < v i (B j)) : P i := by
    obtain ⟨g,hg⟩ := hp
    exact incl i ⟨g,hg,j,ne,high.trans_le ((hv i).2.2 _ _ (subset_insert _ _))⟩
  let z (j) := v j (B j) = u j
  obtain ⟨r,down⟩ := Charity.rank z
    (fun j i => v i (B j) = u i + (v j (B j) - u j)) esc
  have stop := blockedThin v B u P reach hn d good opt r down
  let need (j : Fin n) := z j ∧ P j
  let Z := univ.filter need
  change R.card < Z.card
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Z ≤ Fintype.card R by simpa using h)
  let D (j : Fin n) := if h : j ∈ Z then insert (e ⟨j,h⟩).val (B j) else ∅
  have separate (j k) (ne : j ≠ k) : Disjoint (D j) (B k) := by
    unfold D
    split
    · rename_i h
      apply Finset.disjoint_insert_left.mpr
      exact ⟨fun bad => Finset.disjoint_left.mp (Charity.apart_pool B k)
        (subR (e ⟨j,h⟩).property) bad, d j k ne⟩
    · simp
  have twice (j k) (ne : j ≠ k) : Disjoint (D j) (D k) := by
    by_cases hk : k ∈ Z
    · have ek : D k = insert (e ⟨k,hk⟩).val (B k) := dif_pos hk
      rw [ek]
      refine Finset.disjoint_insert_right.mpr ⟨?_,separate j k ne⟩
      unfold D
      split
      · rename_i hj
        intro bad
        rcases Finset.mem_insert.mp bad with eq|mem
        · exact ne (congrArg Subtype.val (e.injective (Subtype.ext eq.symm)))
        · exact Finset.disjoint_left.mp (Charity.apart_pool B j) (subR (e ⟨k,hk⟩).property) mem
      · simp
    · have ek : D k = ∅ := dif_neg hk
      simp [ek]
  have supply (j : Fin n) : ∃ S ⊆ D j, ∃ a, P a ∧
      (need j → Charity.Bid v u S a ∧ (u a < v a S ∨ (u a = v a S ∧ (B j).card < S.card))) := by
    by_cases hZ : need j
    · have hj : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hZ⟩
      have ed : D j = insert (e ⟨j,hj⟩).val (B j) := dif_pos hj
      by_cases high : ∃ i, u i < v i (D j)
      · obtain ⟨S,hs,a,bid,pos⟩ := Charity.carve v u hn (D j) high
        have liveA : P a := by
          by_cases eqa : a = j
          · exact eqa.symm ▸ hZ.2
          exact incl a ⟨_,(e ⟨j,hj⟩).property,j,eqa,
            pos.trans_le ((hv a).2.2 _ _ (hs.trans ed.le))⟩
        exact ⟨S,hs,a,liveA,fun _ => ⟨bid,Or.inl pos⟩⟩
      push Not at high
      have sub : B j ⊆ D j := ed.symm ▸ Finset.subset_insert _ _
      have eq : u j = v j (D j) :=
        le_antisymm (hZ.1.symm.le.trans ((hv j).2.2 _ _ sub)) (high j)
      refine ⟨D j,Finset.Subset.refl _,j,hZ.2,fun _ => ⟨⟨?_,?_⟩,Or.inr ⟨eq,?_⟩⟩⟩
      · intro i; rw [eq,sub_self,add_zero]; exact high i
      · intro i g _
        exact ((hv i).2.2 _ _ (Finset.erase_subset _ _)).trans (high i)
      · have miss : (e ⟨j,hj⟩).val ∉ B j :=
          fun bad => Finset.disjoint_left.mp (Charity.apart_pool B j) (subR (e ⟨j,hj⟩).property) bad
        rw [ed,Finset.card_insert_of_notMem miss]
        omega
    · exact ⟨∅,Finset.empty_subset _,a₀,ha₀,fun h => (hZ h).elim⟩
  choose T ts a ok using supply
  exact stop T a (fun j => (ok j).1) (fun j eq lt => (ok j).2 ⟨eq,lt⟩)
    (fun j k ne => Disjoint.mono_left (ts j) (separate j k ne))
    (fun j k ne _ => Disjoint.mono (ts j) (ts k) (twice j k ne))

open scoped Classical in
lemma thin (hn : 0 < n)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i))
    (d : Apart B) (good : OK v B u) (opt : Best v B)
    (esc : ∀ S : Finset (Fin n), S.Nonempty →
      (∀ j ∈ S, ¬ v j (B j) = u j) →
      ∃ j ∈ S, ∃ i, i ∉ S ∧ v i (B j) = u i + (v j (B j) - u j))
    (R : Finset (Fin m)) (subR : R ⊆ pool B) (hp : R.Nonempty) :
    R.card < (univ.filter fun i => v i (B i) = u i ∧ live v B u R i).card := by
  classical
  have go := grow v B u hn hv d good opt esc R subR hp
  by_cases ex : ∃ i, live v B u R i
  · obtain ⟨i,hi⟩ := ex
    exact go _ i hi (fun _ h => h)
  let b : Fin n := ⟨0,hn⟩
  have h := go (fun i => i = b) b rfl (fun i e => (ex ⟨i,e⟩).elim)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp ((show 1 ≤ R.card from card_pos.mpr hp).trans_lt h)
  have ei : i = b := (mem_filter.mp hi).2.2
  have ej : j = b := (mem_filter.mp hj).2.2
  exact (ne (ei.trans ej.symm)).elim

end ThinMarket

open scoped Classical in
open Finset in
/-- For a positive number n of agents with normalized monotone real valuations of m goods, let d count the agents who strictly prefer the complement of some positively valued set to that set. There exist disjoint bundles and nonnegative subsidies eliminating envy. Before payments, no agent envies the unassigned pool or any bundle after any one good is removed. For every permutation assigning the bundles to agents, replacing the bundle assigned to any one agent by a copy of any original bundle with any one of its goods removed gives total value at most that of the original allocation. The number of unassigned goods is at most the minimum of m minus n and d minus one, with both differences floored at zero. If the pool is nonempty every agent receives strictly positive value. For each nonempty subset R of the pool, the number of agents i satisfying both of the following conditions is strictly larger than |R|. Agent i receives a subsidy at least as large as every other subsidy. There exist a good g in R and another agent j such that i values the union of j’s bundle and {g} strictly above i’s own bundle. Both comparisons of bundle values here and in the EFX and replacement tests ignore payments. -/
theorem partial_efx_leftover_expansion {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) :
    ∃ (B : Fin n → Finset (Fin m)) (p : Fin n → ℝ),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) ∧
      (∀ i, v i (univ.biUnion B)ᶜ ≤ v i (B i)) ∧
      (∀ i j, ∀ g ∈ B j, v i ((B j).erase g) ≤ v i (B i)) ∧
      (∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), ∀ g ∈ B j,
        (∑ h ∈ univ.erase i, v h (B (π h))) + v i ((B j).erase g) ≤ ∑ h, v h (B h)) ∧
      ((univ.biUnion B)ᶜ.Nonempty → ∀ i, 0 < v i (B i)) ∧
      ((univ.biUnion B)ᶜ).card ≤ min (m-n)
        ((univ.filter fun i => ∃ S, 0 < v i S ∧ v i S < v i Sᶜ).card - 1) ∧
      ∀ R ⊆ (univ.biUnion B)ᶜ, R.Nonempty →
        R.card < (univ.filter fun i =>
          (∀ l, p l ≤ p i) ∧ ∃ g ∈ R, ∃ j, i ≠ j ∧ v i (B i) < v i (insert g (B j))).card := by
  classical
  obtain ⟨B,d,feas,opt⟩ := Charity.best v (fun i => (hv i).1)
  obtain ⟨u,good,esc⟩ := Charity.bestNet v B feas
  let q := fun j => v j (B j) - u j
  have qn (j) : 0 ≤ q j := sub_nonneg.mpr (good.2.1 j)
  obtain ⟨b,_,top⟩ := exists_max_image univ q ⟨⟨0,hn⟩,mem_univ _⟩
  have safe (i) : v i (Charity.pool B) ≤ u i := by
    by_contra! h
    obtain ⟨r,down⟩ := Charity.rank (fun j => v j (B j) = u j)
      (fun j i => v i (B j) = u i + (v j (B j) - u j)) esc
    obtain ⟨S,hs,a,bid,pos⟩ := Charity.carve v u hn _ ⟨i,h⟩
    exact Charity.blocked v B u hn d good opt r down
      (fun _ => S) (fun _ => a) (fun _ _ => ⟨bid,Or.inl pos⟩)
      (fun _ k _ => Disjoint.mono_left hs (Charity.apart_pool B k))
      (fun _ _ _ ne => (ne rfl).elim)
  refine ⟨B,fun i => q b - q i,d,
    fun i => sub_nonneg.mpr (top i (mem_univ _)),?_,
    fun i => (safe i).trans (good.2.1 i),
    fun i j g hg => (good.2.2.2 i j g hg).trans (good.2.1 i),?_,
    ThinMarket.positive v B u hn hv d good opt esc,?_,?_⟩
  · intro i j
    unfold q
    linarith only [good.2.2.1 i j]
  · intro π i j g hg
    have le (h) (_ : h ∈ univ.erase i) : v h (B (π h)) ≤ u h + q (π h) :=
      good.2.2.1 h (π h)
    have eq : (∑ h, (u h + q (π h))) = ∑ h, v h (B h) := by
      rw [sum_add_distrib,Equiv.sum_comp π q,← sum_add_distrib]
      simp [q]
    rw [← eq]
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_add (sum_le_sum le) ((good.2.2.2 i j g hg).trans
      (le_add_of_nonneg_right (qn _)))
  · by_cases hp : (Charity.pool B).Nonempty
    · have pos := ThinMarket.positive v B u hn hv d good opt esc hp
      apply le_min
      · have each (i) : 1 ≤ (B i).card := by
          by_contra! h
          have e : B i = ∅ := card_eq_zero.mp (by omega)
          have a := pos i
          rw [e,(hv i).1] at a
          exact lt_irrefl _ a
        have count := sum_le_sum (s := univ) (fun i _ => each i)
        simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at count
        rw [card_compl,Fintype.card_fin,card_biUnion (fun i _ j _ => d i j)]
        exact Nat.sub_le_sub_left count _
      · have h := ThinMarket.thin v B u hn hv d good opt esc _ (Subset.refl _) hp
        have lt : (Charity.pool B).card <
            (univ.filter fun i => ∃ S, 0 < v i S ∧ v i S < v i Sᶜ).card := by
          apply h.trans_le
          apply card_le_card
          intro i hi
          obtain ⟨e,g,hg,j,ne,gain⟩ := (mem_filter.mp hi).2
          have sub : insert g (B j) ⊆ (B i)ᶜ := by
            intro x hx
            apply mem_compl.mpr
            rcases mem_insert.mp hx with h|h
            · subst x
              exact fun bad => disjoint_left.mp (Charity.apart_pool B i) hg bad
            exact fun bad => disjoint_left.mp (d i j ne) bad h
          exact mem_filter.mpr ⟨mem_univ _,B i,pos i,
            (e.le.trans_lt gain).trans_le ((hv i).2.2 _ _ sub)⟩
        exact Nat.le_sub_one_of_lt lt
    · have e := not_nonempty_iff_eq_empty.mp hp
      unfold Charity.pool at e
      simp [e]
  · intro R sub hp
    apply (ThinMarket.thin v B u hn hv d good opt esc R sub hp).trans_le
    apply card_le_card
    intro i hi
    obtain ⟨e,g,hg,j,ne,gain⟩ := (mem_filter.mp hi).2
    have qi : q i = 0 := sub_eq_zero.mpr e
    exact mem_filter.mpr ⟨mem_univ _,fun l =>
      sub_le_sub le_rfl (qi.le.trans (qn l)),g,hg,j,ne,e.le.trans_lt gain⟩
