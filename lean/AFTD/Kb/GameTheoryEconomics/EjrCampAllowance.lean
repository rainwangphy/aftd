import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampSlots
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# ejr_camp_allowance

Topic: social_choice   Node: 6750fe89ea84

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Consider a group S of at most N voters, with N positive. Its ballots contain D and are contained in T. Assume a nested plan meeting the strict quota demands on S after deleting D. Let q be a monotone allowance covering the strict quota of S in population N up to the cap |T|. Against any nested public plan P there is a nested selection meeting all strict demands inside S in population N, including at least min(q,|D|) candidates of D. The cost outside P is at most q minus the number of D already in P, truncated at zero, at every size up to m.
-/

open Finset EJRCamp

theorem ejr_camp_allowance {n m N : ℕ} {S : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
    (hn : 0 < N) (ha : S.card ≤ N) (D : Finset (Fin m)) (allD : ∀ i ∈ S, D ⊆ A i)
    (inside : ready (fun i => A i \ D) S)
    (T : Finset (Fin m)) (dt : D ⊆ T) (cover : ∀ i ∈ S, A i ⊆ T)
    (q : ℕ → ℕ) (mq : Monotone q) (qq : ∀ k, k ≤ m → min (quota N S.card k) T.card ≤ q k)
    (P : ℕ → Finset (Fin m)) (grow : Monotone P) :
    ∃ V : ℕ → Finset (Fin m), Monotone V ∧ ∀ k, k ≤ m →
      (V k \ P k).card ≤ q k - (D ∩ P k).card ∧
      min (q k) D.card ≤ (D ∩ V k).card ∧ meets A S N k (V k) := by
  classical
  obtain ⟨W,mw,ok⟩ := inside
  let r := fun k => quota N S.card k - D.card
  have mr : Monotone r := fun _ _ lt => Nat.sub_le_sub_right (mono N S.card lt) _
  obtain ⟨U,mu,us⟩ := ejr_camp_slots q mq P D grow
  let V := fun k => U k ∪ ((W (r k) ∩ T) \ D)
  refine ⟨V,fun _ _ h => union_subset_union (mu h)
    (sdiff_subset_sdiff (inter_subset_inter (mw (mr h)) Subset.rfl) Subset.rfl),?_⟩
  intro k km
  have small : r k ≤ m :=
    (Nat.sub_le _ _).trans ((room hn ha).trans km)
  obtain ⟨cost,hit⟩ := ok _ small
  obtain ⟨sub,siz,extra⟩ := us k km
  have bound := qq k km
  have dtc := card_le_card dt
  refine ⟨?_,siz.trans (card_le_card (show U k ⊆ D ∩ V k from
    fun _ h => mem_inter.mpr ⟨sub h,mem_union_left _ h⟩)),?_⟩
  · by_cases low : q k < D.card
    · have z : W (r k) = ∅ := card_eq_zero.mp (by change (W (r k)).card ≤ quota N S.card k - D.card at cost; omega)
      simpa [V,z] using extra
    have cover' : V k \ P k ⊆ (D \ P k) ∪ ((W (r k) ∩ T) \ D) := by
      intro c hc
      obtain ⟨cv,cp⟩ := mem_sdiff.mp hc
      rcases mem_union.mp cv with cu|cw
      · exact mem_union_left _ (mem_sdiff.mpr ⟨sub cu,cp⟩)
      exact mem_union_right _ cw
    apply (card_le_card cover').trans ((card_union_le _ _).trans ?_)
    have u := card_sdiff_add_card_inter D (P k)
    have w1 := card_le_card (show ((W (r k) ∩ T) \ D) ⊆ W (r k) from
      sdiff_subset.trans inter_subset_left)
    have w2 := card_le_card (show ((W (r k) ∩ T) \ D) ⊆ T \ D from
      sdiff_subset_sdiff inter_subset_right Subset.rfl)
    rw [card_sdiff_of_subset dt] at w2
    change (W (r k)).card ≤ quota N S.card k - D.card at cost
    omega
  intro l hl G gs due many
  have le := card_le_card gs
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) due))
  have large : l ≤ q k := by
    have c : common A G ⊆ T := fun _ h => cover i (gs hi) ((mem_filter.mp h).2 i hi)
    exact (le_min (below hn (due.trans_le (Nat.mul_le_mul_left _ le)))
      (many.trans (card_le_card c))).trans bound
  by_cases lb : l ≤ D.card
  · refine ⟨i,hi,(le_min large lb).trans (siz.trans (card_le_card ?_))⟩
    exact fun c cu => mem_inter.mpr ⟨allD i (gs hi) (sub cu),mem_union_left _ cu⟩
  have rem : l-D.card ≤ (common (fun i => A i \ D) G).card := by
    have e : common A G \ D ⊆ common (fun i => A i \ D) G := by
      intro c h
      obtain ⟨u,v⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_univ _,fun i gi => mem_sdiff.mpr ⟨(mem_filter.mp u).2 i gi,v⟩⟩
    exact le_trans (Nat.sub_le_sub_right many D.card)
      ((le_card_sdiff _ _).trans (card_le_card e))
  obtain ⟨i,hi,rep⟩ := hit (l-D.card) (by omega) G gs
    (ejr_camp_clock hn le due (lt_of_not_ge lb)) rem
  have eq := eq_of_subset_of_card_le sub (by omega)
  let B := (A i \ D) ∩ W (r k)
  have sep : Disjoint D B :=
    disjoint_left.mpr fun _ dc bc => (mem_sdiff.mp (mem_inter.mp bc).1).2 dc
  have big : D ∪ B ⊆ A i ∩ V k := by
    intro c cc
    rcases mem_union.mp cc with dc|bc
    · exact mem_inter.mpr ⟨allD i (gs hi) dc,mem_union_left _ (eq.symm ▸ dc)⟩
    obtain ⟨s,t⟩ := mem_inter.mp bc
    exact mem_inter.mpr ⟨(mem_sdiff.mp s).1,mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨t,cover i (gs hi) (mem_sdiff.mp s).1⟩,(mem_sdiff.mp s).2⟩)⟩
  refine ⟨i,hi,le_trans ?_ (card_le_card big)⟩
  rw [card_union_of_disjoint sep]
  change l-D.card ≤ B.card at rep
  omega
