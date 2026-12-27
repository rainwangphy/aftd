import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_crossing_projection_core

Topic: social_choice   Node: 42794f06a4a4

Provenance: helper lemma. OP-22, arXiv:2007.01795 open question 2. Compare arXiv:2302.01989 Proposition 8 for two adjacent sizes and arXiv:2612.35194 page 2 for the open prefix question. This extends the three-size argument in ejr_ranking_window.

Let n be positive, a ≤ t, H ⊆ S be voter sets, and H be h-cohesive at t. Assume for each positive demand r at k in [a,t] of a cohesive group inside S meeting H, and each family of (h+1)-cohesive groups at t inside S with nonempty pairwise disjoint intersections with H, that min(h,r) plus the family size times max(0,r−h) is at most |H| k/n. Then nested sets of candidates within this budget |H| k/n can meet every such EJR obligation at each k in [a,t].
-/

open Finset

private theorem ejr_pack_traces {n : ℕ} (H : Finset (Fin n)) (w : Finset (Fin n) → ℕ)
    (T : Finset (Finset (Fin n))) (meet : ∀ F ∈ T, ¬ Disjoint F H) :
    ∃ D ⊆ T, (∀ G ∈ D, ∀ J ∈ D, G ≠ J → Disjoint (G ∩ H) (J ∩ H)) ∧
      ∀ F ∈ T, ∃ G ∈ D, w F ≤ w G ∧ ∃ i ∈ F, i ∈ G ∧ i ∈ H := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · subst T
      exact ⟨∅,Subset.rfl,by simp⟩
    obtain ⟨G,gT,top⟩ := T.exists_max_image w ne
    let R := T.filter fun F => Disjoint (F ∩ H) (G ∩ H)
    have rt : R ⊆ T := filter_subset _ _
    have smaller : R ⊂ T := by
      refine ⟨rt,fun sub => ?_⟩
      obtain ⟨i,gi,hi⟩ := not_disjoint_iff.mp (meet _ gT)
      have mem : i ∈ G ∩ H := mem_inter.mpr ⟨gi,hi⟩
      exact disjoint_left.mp (mem_filter.mp (sub gT)).2 mem mem
    obtain ⟨D,dr,pair,cover⟩ := ih R smaller (fun F fr => meet F (rt fr))
    refine ⟨insert G D,insert_subset gT (dr.trans rt),?_,?_⟩
    · intro J jD K kD diff
      rcases mem_insert.mp jD with rfl|jd <;> rcases mem_insert.mp kD with rfl|kd
      · exact (diff rfl).elim
      · exact (mem_filter.mp (dr kd)).2.symm
      · exact (mem_filter.mp (dr jd)).2
      · exact pair _ jd _ kd diff
    intro F fT
    by_cases dis : Disjoint (F ∩ H) (G ∩ H)
    · obtain ⟨J,jd,prop⟩ := cover F (mem_filter.mpr ⟨fT,dis⟩)
      exact ⟨J,mem_insert_of_mem jd,prop⟩
    obtain ⟨i,fi,gi⟩ := not_disjoint_iff.mp dis
    exact ⟨G,mem_insert_self ..,top F fT,i,(mem_inter.mp fi).1,mem_inter.mp gi⟩

set_option maxHeartbeats 1500000 in

theorem ejr_crossing_projection_core {n m a t h : ℕ}
    (A : Fin n → Finset (Fin m)) (S H : Finset (Fin n))
    (hn : 0 < n) (atop : a ≤ t) (hs : H ⊆ S)
    (hc : is_ejr_cohesive_group A t h H)
    (budget : ∀ k, a ≤ k → k ≤ t →
      ∀ r, 1 ≤ r → ∀ F ⊆ S, is_ejr_cohesive_group A k r F → ¬ Disjoint F H →
      ∀ D : Finset (Finset (Fin n)),
        (∀ G ∈ D, G ⊆ S ∧ is_ejr_cohesive_group A t (h+1) G ∧ ¬ Disjoint G H) →
        (∀ G ∈ D, ∀ J ∈ D, G ≠ J → Disjoint (G ∩ H) (J ∩ H)) →
        (min h r + D.card * (r-h))*n ≤ H.card*k) :
    ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, a ≤ k → k ≤ t →
      (U k).card * n ≤ H.card * k ∧
      ∀ r, 1 ≤ r → ∀ F ⊆ S, is_ejr_cohesive_group A k r F →
        ¬ Disjoint F H → ∃ i ∈ F, r ≤ (A i ∩ U k).card := by
  classical
  let common (G : Finset (Fin n)) := univ.filter fun c => ∀ i ∈ G, c ∈ A i
  let T := S.powerset.filter fun G => is_ejr_cohesive_group A t (h+1) G ∧ ¬ Disjoint G H
  obtain ⟨D,ds,pair,cover⟩ := ejr_pack_traces H (fun F => (common F).card) T
    (fun _ fg => (mem_filter.mp fg).2.2)
  have valid : ∀ G ∈ D, G ⊆ S ∧ is_ejr_cohesive_group A t (h+1) G ∧ ¬ Disjoint G H := by
    intro G gd
    obtain ⟨ps,ok⟩ := mem_filter.mp (ds gd)
    exact ⟨mem_powerset.mp ps,ok⟩
  let claim (k r : ℕ) := r = 0 ∨ ∃ F ⊆ S, is_ejr_cohesive_group A k r F ∧ ¬ Disjoint F H
  let d (k : ℕ) := Nat.findGreatest (claim k) m
  have attained (k : ℕ) : claim k (d k) :=
    Nat.findGreatest_spec (P := claim k) (Nat.zero_le m) (Or.inl rfl)
  have dm : Monotone d := by
    intro j k jk
    apply Nat.le_findGreatest (P := claim k) (show d j ≤ m from Nat.findGreatest_le _)
    rcases attained j with zero|⟨F,fs,fc,meet⟩
    · exact Or.inl zero
    exact Or.inr ⟨F,fs,⟨fc.1.trans (Nat.mul_le_mul_left _ jk),fc.2⟩,meet⟩
  obtain ⟨B,bH,b⟩ := exists_subset_card_eq (show h ≤ (common H).card from hc.2)
  let P (E : Finset (Fin m)) (j : ℕ) := (E.toList.take j).toFinset
  have sub (E : Finset (Fin m)) (j : ℕ) : P E j ⊆ E := by
    intro x hx
    exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have nest (E : Finset (Fin m)) (i j : ℕ) (w : i ≤ j) : P E i ⊆ P E j := by
    intro x hx
    apply List.mem_toFinset.mpr
    apply List.mem_of_mem_take (i:=i)
    rw [List.take_take,min_eq_left w]
    exact List.mem_toFinset.mp hx
  have count (E : Finset (Fin m)) (j : ℕ) : (P E j).card = min j E.card := by
    have nod : (E.toList.take j).Nodup := (List.take_sublist _ _).nodup E.nodup_toList
    unfold P
    rw [List.toFinset_card_of_nodup nod,List.length_take,length_toList]
  let more (k : ℕ) (G : Finset (Fin n)) := P (common G \ B) (d k - h)
  let U (k : ℕ) := P B (d k) ∪ D.biUnion (more k)
  have um : Monotone U := by
    intro j k jk
    refine union_subset_union (nest B _ _ (dm jk)) ?_
    intro x hx
    obtain ⟨G,gd,xg⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨G,gd,nest _ _ _ (Nat.sub_le_sub_right (dm jk) h) xg⟩
  refine ⟨U,um,?_⟩
  intro k ak kt
  constructor
  · have total : (U k).card ≤ min h (d k) + D.card * (d k - h) := by
      refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
      · rw [count,b,min_comm]
      refine card_biUnion_le_card_mul D (more k) _ ?_
      intro G _
      unfold more
      rw [count]
      exact min_le_left _ _
    apply (Nat.mul_le_mul_right n total).trans
    by_cases z : d k = 0
    · simp [z]
    obtain ⟨F,fs,fc,mh⟩ := (attained k).resolve_left z
    exact budget k ak kt (d k) (Nat.pos_of_ne_zero z) F fs fc mh D valid pair
  intro r _ F fs fc meet
  have rm : r ≤ m := fc.2.trans ((card_le_univ _).trans (by simp))
  have rd : r ≤ d k := Nat.le_findGreatest (P := claim k) rm (Or.inr ⟨F,fs,fc,meet⟩)
  have base (i) (hi : i ∈ H) : P B (d k) ⊆ A i ∩ U k :=
    subset_inter (fun _ hx => (mem_filter.mp (bH (sub B _ hx))).2 i hi) subset_union_left
  rcases le_or_gt r h with low|high
  · obtain ⟨i,fi,hi⟩ := not_disjoint_iff.mp meet
    refine ⟨i,fi,le_trans ?_ (card_le_card (base i hi))⟩
    rw [count,b]
    exact le_min rd low
  have big : is_ejr_cohesive_group A t (h+1) F :=
    ⟨(Nat.mul_le_mul_right n high).trans (fc.1.trans (Nat.mul_le_mul_left _ kt)),(show h+1 ≤ r from high).trans fc.2⟩
  obtain ⟨G,gd,w,i,fi,gi,hi⟩ := cover F (mem_filter.mpr ⟨mem_powerset.mpr fs,big,meet⟩)
  have extra : more k G ⊆ A i ∩ U k := by
    intro x hx
    have cx := (mem_sdiff.mp (sub (common G \ B) (d k - h) hx)).1
    exact mem_inter.mpr ⟨(mem_filter.mp cx).2 i gi,mem_union_right _ (mem_biUnion.mpr ⟨G,gd,hx⟩)⟩
  have sep : Disjoint (P B (d k)) (more k G) :=
    Disjoint.mono (sub B _) (sub (common G \ B) _) disjoint_sdiff
  refine ⟨i,fi,le_trans ?_ (card_le_card (union_subset (base i hi) extra))⟩
  rw [card_union_of_disjoint sep,count,b]
  unfold more
  rw [count]
  have room := card_le_card_sdiff_add_card (s:=common G) (t:=B)
  have bound : r ≤ (common G).card := fc.2.trans w
  omega
