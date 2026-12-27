import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# partial_efx_envy_freeable_few_leftovers

Topic: fair_division   Node: 2c32ac6c8573

Provenance: original. Related work: OP-4563, IN-2947. Experiment 82398. Bounded charity variant of simultaneous EFX and envy-freeability. Combines the minimally envied subset idea in arXiv:1907.04596 with exchange cycles related to arXiv:2612.40813, using net utilities as thresholds.

For any positive number n of agents and any finite number of goods, suppose the agents have monotone real valuations of bundles with value zero on the empty bundle. There are pairwise disjoint bundles and nonnegative subsidies such that adding the subsidies to the bundle values eliminates all envy. Before subsidies each agent values its bundle at least as much as all the unassigned goods together and at least as much as any other bundle after removal of any one of its goods. The number of unassigned goods is less than n and in fact strictly smaller than the number of agents receiving the largest subsidy.
-/

set_option maxHeartbeats 1500000
namespace Charity
open Finset

lemma rotate {n : ℕ} (hn : 0 < n) (z : Fin n → Prop) (r : Fin n → ℕ)
    (f : Fin n → Fin n) (desc : ∀ j, ¬ z j → r (f j) < r j) :
    ∃ (s : Finset (Fin n)) (π : Equiv.Perm (Fin n)), (∃ j ∈ s, z j) ∧
      (∀ j ∈ s, π j = f j) ∧ (∀ j, j ∉ s → π j = j) := by
  classical
  let F := univ.filter fun s : Finset (Fin n) => s.Nonempty ∧ ∀ j ∈ s, f j ∈ s
  have full : univ ∈ F :=
    mem_filter.mpr ⟨mem_univ _, ⟨⟨0, hn⟩, mem_univ _⟩, fun _ _ => mem_univ _⟩
  obtain ⟨s, hs, least⟩ := exists_min_image F card ⟨univ, full⟩
  obtain ⟨non, closed⟩ := (mem_filter.mp hs).2
  obtain ⟨a, ha, lo⟩ := exists_min_image s r non
  have za : z a := by
    by_contra h
    exact (desc a h).not_ge (lo _ (closed a ha))
  have sub : s.image f ⊆ s := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact closed i hi
  have inF : s.image f ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ⟨f a, mem_image_of_mem f ha⟩, ?_⟩
    exact fun _ hj => mem_image_of_mem f (sub hj)
  have stable : s.image f = s := eq_of_subset_of_card_le sub (least _ inF)
  let g := fun j => if j ∈ s then f j else j
  have onto : Function.Surjective g := by
    intro j
    by_cases hj : j ∈ s
    · have hj' : j ∈ s.image f := by rwa [stable]
      obtain ⟨i, hi, h⟩ := mem_image.mp hj'
      exact ⟨i, by simp [g, hi, h]⟩
    · exact ⟨j, if_neg hj⟩
  refine ⟨s, Equiv.ofBijective g (Finite.surjective_iff_bijective.mp onto), ⟨a, ha, za⟩, ?_, ?_⟩
  · exact fun _ hj => if_pos hj
  · exact fun _ hj => if_neg hj

lemma rank {n : ℕ} (z : Fin n → Prop) (E : Fin n → Fin n → Prop)
    (esc : ∀ S : Finset (Fin n), S.Nonempty → (∀ j ∈ S, ¬ z j) →
      ∃ j ∈ S, ∃ i, i ∉ S ∧ E j i) :
    ∃ r : Fin n → ℕ, ∀ j, ¬ z j → ∃ i, E j i ∧ r i < r j := by
  classical
  let F := univ.filter fun S : Finset (Fin n) =>
    ∃ r : Fin n → ℕ, ∀ j ∈ S, ¬ z j → ∃ i ∈ S, E j i ∧ r i < r j
  have init : ∅ ∈ F := mem_filter.mpr ⟨mem_univ _, fun _ => 0, by simp⟩
  obtain ⟨S, hS, best⟩ := exists_max_image F card ⟨∅, init⟩
  obtain ⟨r, hr⟩ := (mem_filter.mp hS).2
  have extendStep (j : Fin n) (hj : j ∉ S) (k : ℕ)
      (step : ¬ z j → ∃ i ∈ S, E j i ∧ r i < k) : False := by
    have ok : insert j S ∈ F := by
      let r' := Function.update r j k
      have same (a : Fin n) (ha : a ∈ S) : r' a = r a :=
        Function.update_of_ne (show a ≠ j from fun h => hj (h ▸ ha)) _ _
      refine mem_filter.mpr ⟨mem_univ _, r', ?_⟩
      intro a ha hza
      rcases mem_insert.mp ha with h | ha
      · subst a
        obtain ⟨i, hi, ei, lt⟩ := step hza
        refine ⟨i, mem_insert_of_mem hi, ei, ?_⟩
        rw [same i hi]
        simpa only [r', Function.update_self] using lt
      · obtain ⟨i, hi, ei, lt⟩ := hr a ha hza
        exact ⟨i, mem_insert_of_mem hi, ei, by rw [same i hi, same a ha]; exact lt⟩
    exact (card_lt_card (ssubset_insert hj)).not_ge (best _ ok)
  have out (j : Fin n) (hj : j ∈ Sᶜ) : ¬ z j := by
    intro hz
    exact extendStep j (mem_compl.mp hj) 0 (fun no => (no hz).elim)
  have all (a : Fin n) : a ∈ S := by
    by_contra ha
    obtain ⟨j, hj, i, hi, ei⟩ := esc Sᶜ ⟨a, mem_compl.mpr ha⟩ out
    have im : i ∈ S := by
      by_contra h
      exact hi (mem_compl.mpr h)
    exact extendStep j (mem_compl.mp hj) (r i + 1) (fun _ => ⟨i, im, ei, Nat.lt_succ_self _⟩)
  refine ⟨r, ?_⟩
  intro j h
  obtain ⟨i, _, e, lt⟩ := hr j (all j) h
  exact ⟨i, e, lt⟩

end Charity
namespace Charity
open Finset
variable {n m : ℕ} (v : Fin n → Finset (Fin m) → ℝ) (B : Fin n → Finset (Fin m))

def OK (u : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧
  (∀ i, u i ≤ v i (B i)) ∧
  (∀ i j, v i (B j) ≤ u i + (v j (B j) - u j)) ∧
  (∀ i j, ∀ g ∈ B j, v i ((B j).erase g) ≤ u i)

lemma bestNet (h : ∃ u, OK v B u) :
    ∃ u, OK v B u ∧ ∀ S : Finset (Fin n), S.Nonempty →
      (∀ j ∈ S, ¬ v j (B j) = u j) →
      ∃ j ∈ S, ∃ i, i ∉ S ∧ v i (B j) = u i + (v j (B j) - u j) := by
  classical
  let K := {u : Fin n → ℝ | OK v B u}
  have compact : IsCompact K := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun i => v i (B i))).of_isClosed_subset ?_ ?_
    · unfold K OK
      simp only [Set.ofPred_and, Set.ofPred_forall]
      repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro) | apply isClosed_le
      all_goals fun_prop
    · intro u hu
      change OK v B u at hu
      exact ⟨fun i => hu.1 i, fun i => hu.2.1 i⟩
  have cont : Continuous (fun u : Fin n → ℝ => ∑ i, u i) := by fun_prop
  obtain ⟨u, hu, top⟩ := compact.exists_isMaxOn (show K.Nonempty from h) cont.continuousOn
  change OK v B u at hu
  refine ⟨u, hu, ?_⟩
  intro S hS pos
  by_contra bad
  obtain ⟨a, ha⟩ := hS
  let pairs := S ×ˢ (univ : Finset (Fin n))
  let slack := fun p : Fin n × Fin n =>
    if p.2 ∈ S then v p.1 (B p.1) - u p.1
    else u p.2 + (v p.1 (B p.1) - u p.1) - v p.2 (B p.1)
  have non : pairs.Nonempty := ⟨(a,a), mem_product.mpr ⟨ha, mem_univ _⟩⟩
  obtain ⟨⟨b,c⟩, hbc, low⟩ := exists_min_image pairs slack non
  let δ := slack (b,c)
  have hb : b ∈ S := (mem_product.mp hbc).1
  have hd : 0 < δ := by
    by_cases hc : c ∈ S
    · have hlt := lt_of_le_of_ne (hu.2.1 b) (Ne.symm (pos b hb))
      simpa only [δ, slack, if_pos hc] using sub_pos.mpr hlt
    · have ne : v c (B b) ≠ u c + (v b (B b) - u b) :=
        fun eq => bad ⟨b, hb, c, hc, eq⟩
      simpa only [δ, slack, if_neg hc] using sub_pos.mpr (lt_of_le_of_ne (hu.2.2.1 c b) ne)
  have le (j : Fin n) (hj : j ∈ S) (i : Fin n) : δ ≤ slack (j,i) :=
    low (j,i) (mem_product.mpr ⟨hj, mem_univ _⟩)
  let w := fun i : Fin n => if i ∈ S then u i + δ else u i
  have up (i) : u i ≤ w i := by
    by_cases hi : i ∈ S
    · simpa only [w, if_pos hi] using (le_add_of_nonneg_right hd.le : u i ≤ u i + δ)
    · simp [w, hi]
  have hw : OK v B w := by
    refine ⟨fun i => (hu.1 i).trans (up i), ?_, ?_,
      fun i j g hg => (hu.2.2.2 i j g hg).trans (up i)⟩
    · intro j
      by_cases hj : j ∈ S
      · have d := le j hj j
        simp only [slack, if_pos hj] at d
        simp only [w, if_pos hj]
        linarith only [d]
      · simpa only [w, if_neg hj] using hu.2.1 j
    · intro i j
      by_cases hj : j ∈ S
      · by_cases hi : i ∈ S
        · simp only [w, if_pos hj, if_pos hi]
          linarith only [hu.2.2.1 i j]
        · have d := le j hj i
          simp only [slack, if_neg hi] at d
          simp only [w, if_pos hj, if_neg hi]
          linarith only [d]
      · have e : w j = u j := if_neg hj
        rw [e]
        linarith only [hu.2.2.1 i j, up i]
  have gain : (∑ i, u i) < ∑ i, w i := by
    refine sum_lt_sum (fun i _ => up i) ⟨a, mem_univ _, ?_⟩
    simp only [w, if_pos ha]
    exact lt_add_of_pos_right _ hd
  exact gain.not_ge (top (show w ∈ K from hw))

end Charity
namespace Charity
open Finset
variable {n m : ℕ}

def Apart (B : Fin n → Finset (Fin m)) := ∀ i j, i ≠ j → Disjoint (B i) (B j)

def pool (B : Fin n → Finset (Fin m)) : Finset (Fin m) := (univ.biUnion B)ᶜ

lemma apart_pool (B : Fin n → Finset (Fin m)) (i : Fin n) : Disjoint (pool B) (B i) := by
  refine disjoint_left.mpr fun g hg h => ?_
  exact mem_compl.mp hg (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)

noncomputable def welfare (v : Fin n → Finset (Fin m) → ℝ) (B : Fin n → Finset (Fin m)) :=
  ∑ i, v i (B i)

def used (B : Fin n → Finset (Fin m)) := ∑ i, (B i).card

variable (v : Fin n → Finset (Fin m) → ℝ)

def Best (B : Fin n → Finset (Fin m)) :=
  ∀ C, Apart C → (∃ w, OK v C w) →
    welfare v C ≤ welfare v B ∧ (welfare v C = welfare v B → used C ≤ used B)

lemma best (hv : ∀ i, v i ∅ = 0) :
    ∃ B, Apart B ∧ (∃ u, OK v B u) ∧ Best v B := by
  classical
  let F := univ.filter fun B => Apart B ∧ ∃ u, OK v B u
  have b : (fun _ => ∅) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,fun i j _ => by simp,fun _ => 0,?_⟩
    simp [OK,hv]
  obtain ⟨A,hA,hw⟩ := exists_max_image F (welfare v) ⟨_,b⟩
  let G := F.filter fun B => welfare v B = welfare v A
  obtain ⟨B,hB,hu⟩ := exists_max_image G used ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  obtain ⟨bf,be⟩ := mem_filter.mp hB
  obtain ⟨d,u⟩ := (mem_filter.mp bf).2
  refine ⟨B,d,u,?_⟩
  intro C dc uc
  have hc : C ∈ F := mem_filter.mpr ⟨mem_univ _,dc,uc⟩
  exact ⟨(hw C hc).trans be.ge, fun eq => hu C (mem_filter.mpr ⟨hc,eq.trans be⟩)⟩

variable (B : Fin n → Finset (Fin m)) (u : Fin n → ℝ)

def Bid (S : Finset (Fin m)) (a : Fin n) :=
  (∀ i, v i S ≤ u i + (v a S - u a)) ∧ (∀ i, ∀ g ∈ S, v i (S.erase g) ≤ u i)

lemma carve (hn : 0 < n)
    (D : Finset (Fin m)) (high : ∃ i, u i < v i D) :
    ∃ S ⊆ D, ∃ a, Bid v u S a ∧ u a < v a S := by
  classical
  let F := D.powerset.filter fun S => ∃ i, u i < v i S
  obtain ⟨S,hS,minS⟩ := exists_min_image F card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), high⟩⟩
  obtain ⟨sd,i,hi⟩ := mem_filter.mp hS
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun j => v j S - u j) ne
  refine ⟨S,mem_powerset.mp sd,a,⟨?_,?_⟩,?_⟩
  · intro k
    linarith only [ha k (mem_univ _)]
  · intro k g hg
    by_contra! e
    have h' : S.erase g ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sd)),k,e⟩
    exact (card_erase_lt_of_mem hg).not_ge (minS _ h')
  · linarith only [hi,ha i (mem_univ _)]

lemma blocked (hn : 0 < n) (d : Apart B) (good : OK v B u) (opt : Best v B)
    (r : Fin n → ℕ)
    (down : ∀ j, ¬ v j (B j) = u j →
      ∃ i, v i (B j) = u i + (v j (B j) - u j) ∧ r i < r j)
    (T : Fin n → Finset (Fin m)) (a : Fin n → Fin n)
    (offers : ∀ j, v j (B j) = u j → Bid v u (T j) (a j) ∧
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
  obtain ⟨s,π,⟨b,hb,zb⟩,hit,miss⟩ := rotate hn z r f (fun j h => (fd j h).2)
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
      have o := offers j onj.2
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

end Charity

theorem partial_efx_envy_freeable_few_leftovers {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) :
    ∃ (B : Fin n → Finset (Fin m)) (p : Fin n → ℝ),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ((Finset.univ.biUnion B)ᶜ).card < n ∧
      (∀ i, v i (Finset.univ.biUnion B)ᶜ ≤ v i (B i)) ∧
      (∀ i j, ∀ g ∈ B j, v i ((B j).erase g) ≤ v i (B i)) ∧
      (∀ i, 0 ≤ p i) ∧ (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) ∧
      ((Finset.univ.biUnion B)ᶜ).card <
        (Finset.univ.filter fun i => ∀ j, p j ≤ p i).card := by
  classical
  obtain ⟨B,d,feas,opt⟩ := Charity.best v (fun i => (hv i).1)
  obtain ⟨u,good,esc⟩ := Charity.bestNet v B feas
  let z (j) := v j (B j) = u j
  obtain ⟨r,down⟩ := Charity.rank z
    (fun j i => v i (B j) = u i + (v j (B j) - u j)) esc
  have stop := Charity.blocked v B u hn d good opt r down
  have safe (i) : v i (Charity.pool B) ≤ u i := by
    by_contra! h
    obtain ⟨S,hs,a,bid,pos⟩ := Charity.carve v u hn _ ⟨i,h⟩
    exact stop (fun _ => S) (fun _ => a) (fun _ _ => ⟨bid,Or.inl pos⟩)
      (fun _ k _ => Disjoint.mono_left hs (Charity.apart_pool B k))
      (fun _ _ _ ne => (ne rfl).elim)
  let Z := Finset.univ.filter z
  have few : (Charity.pool B).card < Z.card := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Z ≤ Fintype.card (Charity.pool B) by simpa using h)
    let D (j : Fin n) := if h : j ∈ Z then insert (e ⟨j,h⟩).val (B j) else ∅
    have separate (j k) (ne : j ≠ k) : Disjoint (D j) (B k) := by
      unfold D
      split
      · rename_i h
        apply Finset.disjoint_insert_left.mpr
        exact ⟨fun bad => Finset.disjoint_left.mp (Charity.apart_pool B k)
          (e ⟨j,h⟩).property bad, d j k ne⟩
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
          · exact Finset.disjoint_left.mp (Charity.apart_pool B j) (e ⟨k,hk⟩).property mem
        · simp
      · have ek : D k = ∅ := dif_neg hk
        simp [ek]
    have supply (j : Fin n) : ∃ S ⊆ D j, ∃ a, z j →
        Charity.Bid v u S a ∧ (u a < v a S ∨ (u a = v a S ∧ (B j).card < S.card)) := by
      by_cases hZ : z j
      · by_cases high : ∃ i, u i < v i (D j)
        · obtain ⟨S,hs,a,bid,pos⟩ := Charity.carve v u hn (D j) high
          exact ⟨S,hs,a,fun _ => ⟨bid,Or.inl pos⟩⟩
        push Not at high
        have hj : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hZ⟩
        have ed : D j = insert (e ⟨j,hj⟩).val (B j) := dif_pos hj
        have sub : B j ⊆ D j := ed.symm ▸ Finset.subset_insert _ _
        have eq : u j = v j (D j) :=
          le_antisymm (hZ.symm.le.trans ((hv j).2.2 _ _ sub)) (high j)
        refine ⟨D j,Finset.Subset.refl _,j,fun _ => ⟨⟨?_,?_⟩,Or.inr ⟨eq,?_⟩⟩⟩
        · intro i; rw [eq,sub_self,add_zero]; exact high i
        · intro i g _
          exact ((hv i).2.2 _ _ (Finset.erase_subset _ _)).trans (high i)
        · have miss : (e ⟨j,hj⟩).val ∉ B j :=
            fun bad => Finset.disjoint_left.mp (Charity.apart_pool B j) (e ⟨j,hj⟩).property bad
          rw [ed,Finset.card_insert_of_notMem miss]
          omega
      · exact ⟨∅,Finset.empty_subset _,j,fun h => (hZ h).elim⟩
    choose T ts a ok using supply
    exact stop T a ok
      (fun j k ne => Disjoint.mono_left (ts j) (separate j k ne))
      (fun j k ne _ => Disjoint.mono (ts j) (ts k) (twice j k ne))
  let q := fun j => v j (B j) - u j
  obtain ⟨b,_,top⟩ := Finset.exists_max_image Finset.univ q
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have zn : Z.card ≤ n := by simpa using Finset.card_le_univ Z
  refine ⟨B,fun i => q b - q i,d,few.trans_le zn,
    fun i => (safe i).trans (good.2.1 i),
    fun i j g hg => (good.2.2.2 i j g hg).trans (good.2.1 i),
    fun i => sub_nonneg.mpr (top i (Finset.mem_univ _)),?_,?_⟩
  · intro i j
    unfold q
    linarith only [good.2.2.1 i j]
  · apply few.trans_le
    apply Finset.card_le_card
    intro i hi
    have eq : q i = 0 := sub_eq_zero.mpr (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j =>
      sub_le_sub le_rfl (eq.le.trans (sub_nonneg.mpr (good.2.1 j)))⟩
