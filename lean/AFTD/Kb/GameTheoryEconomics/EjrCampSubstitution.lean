import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampAllowance
import AFTD.Kb.GameTheoryEconomics.EjrCampClock

/-!
# ejr_camp_substitution

Topic: social_choice   Node: 2b79da79802c

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Let B be a block in a nonempty electorate S. Ballots on B contain D and lie in T, with D contained in T. Voters outside B in S approve no member of T outside D. Suppose strict quota plans exist on B after deleting D and on S after replacing each ballot in B by T. Then a strict quota plan exists on S for the original ballots.
-/

open Finset EJRCamp

theorem ejr_camp_substitution {n m : ℕ} {S B : Finset (Fin n)} {A : Fin n → Finset (Fin m)}
    (hs : 0 < S.card) (bs : B ⊆ S) (D T : Finset (Fin m)) (dt : D ⊆ T)
    (inc : ∀ i ∈ B, D ⊆ A i ∧ A i ⊆ T)
    (sep : ∀ i ∈ S, i ∉ B → A i ∩ T ⊆ D)
    (inside : ready (fun i => A i \ D) B)
    (outer : ready (fun i => if i ∈ B then T else A i) S) :
    ready A S := by
  classical
  by_cases empty : B = ∅
  · simpa [empty] using outer
  let A' := fun i => if i ∈ B then T else A i
  obtain ⟨U,mu,good⟩ := outer
  let q := fun k => (T ∩ U k).card
  have mq : Monotone q := fun _ _ lt => card_le_card (inter_subset_inter Subset.rfl (mu lt))
  have due (k) (km : k ≤ m) : min (quota S.card B.card k) T.card ≤ q k := by
    let l := min (quota S.card B.card k) T.card
    by_cases e : 1 ≤ l
    · have a : l*S.card < (k+1)*B.card := by
        have z := (Nat.le_div_iff_mul_le hs).mp
          (show l ≤ ((k+1)*B.card-1)/S.card from min_le_left _ _)
        have b : 0 < (k+1)*B.card := Nat.mul_pos (Nat.succ_pos k) (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
        omega
      have sub : T ⊆ common A' B := by
        intro c hc
        exact mem_filter.mpr ⟨mem_univ _,fun i ib => by simpa only [A',if_pos ib] using hc⟩
      obtain ⟨i,ib,z⟩ := (good k km).2 l e B bs a
        ((min_le_right _ _).trans (card_le_card sub))
      simp only [if_pos ib] at z
      exact z
    exact (show l = 0 by omega).le.trans (Nat.zero_le _)
  let P := fun k => U k \ (T \ D)
  have mp : Monotone P := fun _ _ lt => sdiff_subset_sdiff (mu lt) Subset.rfl
  obtain ⟨V,mv,ok⟩ := ejr_camp_allowance hs (card_le_card bs) D
    (fun i hi => (inc i hi).1) inside T dt (fun i hi => (inc i hi).2) q mq due P mp
  refine ⟨fun k => P k ∪ V k,fun _ _ h => union_subset_union (mp h) (mv h),?_⟩
  intro k km
  obtain ⟨budget,out⟩ := good k km
  obtain ⟨cost,extra,sat⟩ := ok k km
  constructor
  · have diff : (T ∩ U k) \ (D ∩ P k) = U k ∩ (T \ D) := by
      ext c
      simp only [P,mem_sdiff,mem_inter]
      tauto
    have eq := card_sdiff_add_card_inter (U k) (T \ D)
    have room' := le_card_sdiff (D ∩ P k) (T ∩ U k)
    rw [diff] at room'
    have cv : P k ∪ V k ⊆ P k ∪ (V k \ P k) := by
      intro c h
      by_cases x : c ∈ P k
      · exact mem_union_left _ x
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left x,x⟩)
    refine (card_le_card cv).trans ((card_union_le _ _).trans ?_)
    change (P k).card + _ ≤ k
    change (P k).card + _ = _ at eq
    unfold q at cost
    omega
  intro l hl G gs a many
  by_cases gb : G ⊆ B
  · obtain ⟨i,ig,rep⟩ := sat l hl G gb a many
    exact ⟨i,ig,rep.trans (card_le_card (inter_subset_inter Subset.rfl subset_union_right))⟩
  have sm : common A G ⊆ common A' G := by
    intro c h
    refine mem_filter.mpr ⟨mem_univ _,fun i gi => ?_⟩
    have x := (mem_filter.mp h).2 i gi
    by_cases ib : i ∈ B
    · simpa [A',ib] using (inc i ib).2 x
    simpa [A',ib] using x
  obtain ⟨i,gi,rep⟩ := out l hl G gs a (many.trans (card_le_card sm))
  refine ⟨i,gi,?_⟩
  by_cases ib : i ∈ B
  · simp only [if_pos ib] at rep
    obtain ⟨j,jg,jb⟩ := not_subset.mp gb
    have small : common A G ⊆ D := by
      intro c cc
      have p := (mem_filter.mp cc).2
      exact sep j (gs jg) jb (mem_inter.mpr ⟨p j jg,(inc i ib).2 (p i gi)⟩)
    exact ((le_min rep (many.trans (card_le_card small))).trans extra).trans
      (card_le_card (inter_subset_inter (inc i ib).1 subset_union_right))
  simp only [if_neg ib] at rep
  apply rep.trans
  apply card_le_card
  intro c h
  obtain ⟨ci,cu⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨ci,mem_union_left _ (mem_sdiff.mpr ⟨cu,fun z =>
    (mem_sdiff.mp z).2 (sep i (gs gi) ib (mem_inter.mpr ⟨ci,(mem_sdiff.mp z).1⟩))⟩)⟩
