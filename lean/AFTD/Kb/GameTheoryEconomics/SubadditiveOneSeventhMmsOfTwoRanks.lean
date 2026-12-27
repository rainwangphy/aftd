import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveMmsGuarantee
import AFTD.Kb.GameTheoryEconomics.MmsPartitionOrZero
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_one_seventh_mms_of_two_ranks

Topic: fair_division   Node: 5592ab31e827

Provenance: helper lemma. OP-4106, IN-2882. Reduction using the MMS partitions of mms_partition_or_zero. See state/campaigns/subadditive_one_seventh_mms/layers.md.

The universal one-seventh maximin share guarantee follows from the following selection principle. For any positive number n of players with increasing winning predicates on finite goods, let the empty set, all singletons and all pairs lose. Give each player disjoint classes with some marked strong, with the number of classes plus the number of strong classes equal to 2n. No six losing sets cover any class, and no seven cover a strong class. The principle asks for disjoint winning bundles.
-/

set_option maxHeartbeats 1400000
namespace MmsSeventhReduction
open Finset

variable {ι α : Type} [DecidableEq ι] [DecidableEq α]

/-- Disjoint witnesses for the agents still to be served. -/
def Pack (W : ι → Finset α → Prop) (I : Finset ι) (R : Finset α) : Prop :=
  ∃ S : ι → Finset α, (∀ i ∈ I, W i (S i) ∧ S i ⊆ R) ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)

-- Serve affordable requests until no request of size at most k remains.
lemma peel (W : ι → Finset α → Prop) (A : Finset ι) (M : Finset α) (k : ℕ)
    (cont : ∀ I ⊆ A, ∀ R ⊆ M, (M \ R).card + k * I.card ≤ k * A.card →
      (∀ i ∈ I, ∀ B ⊆ R, B.card ≤ k → ¬ W i B) → Pack W I R) :
    Pack W A M := by
  suffices aux : ∀ I ⊆ A, ∀ R ⊆ M, (M \ R).card + k * I.card ≤ k * A.card →
      Pack W I R from aux A (Subset.refl _) M (Subset.refl _) (by simp)
  intro I
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro ia R rm bound
    by_cases small : ∀ i ∈ I, ∀ B ⊆ R, B.card ≤ k → ¬ W i B
    · exact cont I ia R rm bound small
    push Not at small
    obtain ⟨i,hi,B,br,c,w⟩ := small
    have rb : R \ B ⊆ M := sdiff_subset.trans rm
    have next_bound : (M \ (R \ B)).card + k * (I.erase i).card ≤ k * A.card := by
      have e : (I.erase i).card + 1 = I.card := card_erase_add_one hi
      rw [← e,mul_add,mul_one] at bound
      have h := card_sdiff_add_card_eq_card br
      have g := card_sdiff_add_card_eq_card rm
      have f := card_sdiff_add_card_eq_card rb
      omega
    obtain ⟨S,r,d⟩ := ih _ (erase_ssubset hi) ((erase_subset i I).trans ia) _ rb next_bound
    have apart {j} (hj : j ∈ I) (ne : j ≠ i) : Disjoint (S j) B := by
      exact disjoint_left.mpr fun _ x y =>
        (mem_sdiff.mp ((r j (mem_erase.mpr ⟨ne,hj⟩)).2 x)).2 y
    refine ⟨fun j => if j = i then B else S j,?_,?_⟩
    · intro j hj
      dsimp only
      by_cases e : j = i
      · subst j
        simpa using And.intro w br
      rw [if_neg e]
      obtain ⟨u,v⟩ := r j (mem_erase.mpr ⟨e,hj⟩)
      exact ⟨u,v.trans sdiff_subset⟩
    intro j hj l hl ne
    dsimp only
    by_cases e : j = i
    · subst j
      rw [if_pos rfl,if_neg ne.symm]
      exact (apart hl ne.symm).symm
    rw [if_neg e]
    by_cases a : l = i
    · subst l
      rw [if_pos rfl]
      exact apart hj e
    rw [if_neg a]
    exact d j (mem_erase.mpr ⟨e,hj⟩) l (mem_erase.mpr ⟨a,hl⟩) ne

-- Keep intact classes twice and classes with one removed item once.
lemma trim {β : Type} [DecidableEq β] (A : Finset β) (loss : β → ℕ)
    (k : ℕ) (budget : (∑ j ∈ A, loss j) + 2*k ≤ 2*A.card) :
    ∃ C S : Finset β, S ⊆ C ∧ S.card + C.card = 2*k ∧ C ⊆ A ∧
      (∀ j ∈ C, loss j ≤ 1) ∧ ∀ j ∈ S, loss j = 0 := by
  let U := A.filter (fun j => loss j ≤ 1)
  let V := A.filter (fun j => loss j = 0)
  have sub : V ⊆ U := by
    intro j hj
    obtain ⟨x,y⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨x,by omega⟩
  have cmp : 2*A.card ≤ (∑ j ∈ A, loss j) + U.card + V.card := by
    have h : (∑ _ ∈ A, (2:ℕ)) ≤
        ∑ j ∈ A, (loss j + (if loss j ≤ 1 then 1 else 0) +
          (if loss j = 0 then 1 else 0)) := by
      apply sum_le_sum
      intro j _
      split_ifs <;> omega
    simpa only [sum_const,smul_eq_mul,mul_comm A.card,sum_add_distrib,sum_boole,Nat.cast_id,U,V]
      using h
  have vu := card_le_card sub
  let c := min (2*k) U.card
  obtain ⟨S,sv,s⟩ := exists_subset_card_eq
    (show 2*k - c ≤ V.card by dsimp [c]; omega)
  obtain ⟨C,sc,cu,hc⟩ := exists_subsuperset_card_eq (sv.trans sub)
    (show S.card ≤ c by dsimp [c] at *; omega) (min_le_right _ _)
  refine ⟨C,S,sc,by dsimp [c] at *; omega,cu.trans (filter_subset _ _),?_,?_⟩
  · exact fun j hj => (mem_filter.mp (cu hj)).2
  exact fun j hj => (mem_filter.mp (sv hj)).2

variable {n m : ℕ}

-- A cover of a class by k losing sets on the remaining goods would force
-- the original value below the loss on removed goods plus k thresholds.
lemma uncover {v : Finset (Fin m) → ℝ}
    (h0 : v ∅ = 0) (mon : is_monotone_valuation v)
    (add : ∀ S T, v (S ∪ T) ≤ v S + v T)
    (R D : Finset (Fin m)) (b : ℝ) {k : ℕ} (hk : 0 < k)
    (h : v (D \ R) + (k:ℝ)*b ≤ v D)
    (f : Fin k → Finset (Fin m)) (hf : ∀ j, ¬ b ≤ v (f j ∩ R)) :
    ∃ z ∈ D, ∀ j, z ∉ f j := by
  let F := fun j => f j ∩ R
  have subad (U : Finset (Fin k)) : v (U.biUnion F) ≤ ∑ j ∈ U, v (F j) := by
    induction U using Finset.induction_on with
    | empty => simp [h0]
    | @insert a U ha ih =>
      rw [biUnion_insert,sum_insert ha]
      exact (add _ _).trans (add_le_add_right ih _)
  have cost : v (univ.biUnion F) < (k:ℝ)*b := by
    have hlt := sum_lt_sum_of_nonempty (s := univ)
      (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,hk⟩,mem_univ _⟩)
      (f := fun j => v (F j)) (g := fun _ => b) (fun j _ => lt_of_not_ge (hf j))
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      using (subad univ).trans_lt hlt
  by_contra! bad
  have cover : D ⊆ (D \ R) ∪ univ.biUnion F := by
    intro x hx
    by_cases r : x ∈ R
    · obtain ⟨j,t⟩ := bad x hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨t,r⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,r⟩)
  have g := (mon.2 _ _ cover).trans (add _ _)
  linarith

lemma classes (hn : 0 < n) {v : Finset (Fin m) → ℝ}
    (h0 : v ∅ = 0) (mon : is_monotone_valuation v)
    (add : ∀ S T, v (S ∪ T) ≤ v S + v T)
    (M R : Finset (Fin m))
    (small : ∀ B ⊆ M, B.card ≤ 1 → ¬ (1/7:ℝ)*maximin_share v n ≤ v B)
    (r k : ℕ) (first : (univ \ M).card + r ≤ n)
    (second : (M \ R).card + 2*k ≤ 2*r) :
    ∃ C S : Finset (Finset (Fin m)), S ⊆ C ∧ S.card + C.card = 2*k ∧
      Set.PairwiseDisjoint (↑C : Set (Finset (Fin m))) id ∧
      (∀ D ∈ C, ∀ f : Fin 6 → Finset (Fin m),
        (∀ j, ¬ (1/7:ℝ)*maximin_share v n ≤ v (f j ∩ R)) → ∃ z ∈ D, ∀ j, z ∉ f j) ∧
      (∀ D ∈ S, ∀ f : Fin 7 → Finset (Fin m),
        (∀ j, ¬ (1/7:ℝ)*maximin_share v n ≤ v (f j ∩ R)) → ∃ z ∈ D, ∀ j, z ∉ f j) := by
  have pos : 0 < maximin_share v n := by
    have low := lt_of_not_ge (small ∅ (empty_subset _) (by simp))
    linarith
  have existsP : ∃ P : Fin m → Fin n, ∀ j, (bundle_of P j).Nonempty := by
    by_contra bad
    exact pos.not_ge ((mms_partition_or_zero hn h0 mon).2 bad)
  obtain ⟨P,hP⟩ := (mms_partition_or_zero hn h0 mon).1 existsP
  let A := (univ : Finset (Fin n)) \ (univ \ M).image P
  let loss := fun j => ((M \ R).filter (fun x => P x = j)).card
  have ra : r ≤ A.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ ((univ \ M).image P))
    rw [card_univ,Fintype.card_fin] at h
    have g : ((univ \ M).image P).card ≤ (univ \ M).card := card_image_le
    dsimp [A]
    omega
  have sumLoss : (∑ j ∈ A, loss j) ≤ (M \ R).card := by
    dsimp [loss]
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  obtain ⟨U,V,vu,card,ua,low,zero⟩ := trim A loss k (by omega)
  have inc (j) (hj : j ∈ U) : bundle_of P j ⊆ M := by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp (ua hj)).2
      (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,no⟩,(mem_filter.mp hx).2⟩)
  have res (j) (hj : j ∈ U) : (bundle_of P j \ R).card ≤ loss j := by
    apply card_le_card
    intro x hx
    obtain ⟨b,c⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨inc j hj b,c⟩,(mem_filter.mp b).2⟩
  have inj : Function.Injective (bundle_of P) := by
    intro i j h
    obtain ⟨x,hx⟩ := (hP i).1
    have hy : x ∈ bundle_of P j := h ▸ hx
    exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  refine ⟨U.image (bundle_of P),V.image (bundle_of P),image_subset_image vu,
    by rw [card_image_of_injective _ inj,card_image_of_injective _ inj,card],?_,?_,?_⟩
  · intro D hD E hE ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    obtain ⟨j,_,rfl⟩ := mem_image.mp hE
    apply disjoint_left.mpr
    intro x a b
    exact ne (congrArg (bundle_of P) ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
  · intro D hD
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hD
    apply uncover h0 mon add R _ _ (by decide : 0 < 6)
    have g := lt_of_not_ge (small _ (sdiff_subset.trans (inc j hj)) ((res j hj).trans (low j hj)))
    norm_num only [Nat.cast_ofNat]
    linarith [(hP j).2]
  intro D hD
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hD
  apply uncover h0 mon add R _ _ (by decide : 0 < 7)
  have g := (res j (vu hj)).trans (zero j hj).le
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero g),h0]
  norm_num only [Nat.cast_ofNat]
  linarith [(hP j).2]

end MmsSeventhReduction

open Finset MmsSeventhReduction

theorem subadditive_one_seventh_mms_of_two_ranks
    (select : ∀ {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}, 0 < n →
      ∀ (W : Fin n → Finset α → Prop) (C strong : Fin n → Finset (Finset α)),
      (∀ i, Monotone (W i)) →
      (∀ i, ¬ W i ∅) →
      (∀ i x y, ¬ W i {x,y}) →
      (∀ i, strong i ⊆ C i) →
      (∀ i, (strong i).card + (C i).card = 2*n) →
      (∀ i, Set.PairwiseDisjoint (↑(C i) : Set (Finset α)) id) →
      (∀ i D, D ∈ C i → ∀ f : Fin 6 → Finset α,
        (∀ j, ¬ W i (f j)) → ∃ z ∈ D, ∀ j, z ∉ f j) →
      (∀ i D, D ∈ strong i → ∀ f : Fin 7 → Finset α,
        (∀ j, ¬ W i (f j)) → ∃ z ∈ D, ∀ j, z ∉ f j) →
      ∃ S : Fin n → Finset α, (∀ i, W i (S i)) ∧ Pairwise fun i j => Disjoint (S i) (S j)) :
    ∀ n : ℕ, 0 < n → subadditive_mms_guarantee (1 / 7) n := by
  classical
  intro n hn m v hv
  let W := fun (i : Fin n) (B : Finset (Fin m)) =>
    (1/7:ℝ)*maximin_share (v i) n ≤ v i B
  have service : Pack W univ univ := by
    apply peel W univ univ 1
    intro A _ M _ first small
    simp only [one_mul,card_univ,Fintype.card_fin] at first
    apply peel W A M 2
    intro I ia R _ second tiny
    by_cases pos : 0 < I.card
    · let e : I ≃ Fin I.card := Fintype.equivFinOfCardEq (by simp)
      let who : Fin I.card → Fin n := fun j => (e.symm j).val
      have active (j) : who j ∈ I := (e.symm j).property
      let U := fun (j : Fin I.card) (D : Finset (Fin m)) => W (who j) (D ∩ R)
      choose C strong sc count dis wk st using fun j : Fin I.card =>
        classes hn (hv (who j)).1 (hv (who j)).2.1 (hv (who j)).2.2
          M R (small (who j) (ia (active j))) A.card I.card first second
      have um (j) : Monotone (U j) := by
        intro D E de h
        exact le_trans h ((hv (who j)).2.1.2 _ _ (inter_subset_inter de (Subset.refl R)))
      have zero (j) : ¬ U j ∅ :=
        tiny (who j) (active j) _ inter_subset_right
          ((card_le_card inter_subset_left).trans (by simp : (∅ : Finset (Fin m)).card ≤ 2))
      have pair (j) (x y : Fin m) : ¬ U j {x,y} := by
        apply tiny (who j) (active j) _ inter_subset_right
        apply (card_le_card inter_subset_left).trans
        exact card_le_two
      obtain ⟨S,win,pw⟩ := select pos U C strong um zero pair sc count dis wk st
      let T := fun i => if h : i ∈ I then S (e ⟨i,h⟩) ∩ R else ∅
      refine ⟨T,?_,?_⟩
      · intro i hi
        dsimp only [T]
        rw [dif_pos hi]
        refine ⟨?_,inter_subset_right⟩
        simpa only [U,who,Equiv.symm_apply_apply] using (win (e ⟨i,hi⟩))
      intro i hi j hj ne
      dsimp only [T]
      rw [dif_pos hi,dif_pos hj]
      exact (pw (show e ⟨i,hi⟩ ≠ e ⟨j,hj⟩ from fun h =>
        ne (congrArg Subtype.val (e.injective h)))).mono inter_subset_left inter_subset_left
    have empty := card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
    subst I
    exact ⟨fun _ => ∅,by simp,by simp⟩
  obtain ⟨S,win,pw⟩ := service
  let σ := fun (x : Fin m) => if h : ∃ i, x ∈ S i then Classical.choose h else (⟨0,hn⟩ : Fin n)
  refine ⟨σ,fun i => le_trans (win i (mem_univ i)).1 ((hv i).2.1.2 _ _ ?_)⟩
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h : ∃ j, x ∈ S j := ⟨i,hx⟩
  dsimp only [σ]
  rw [dif_pos h]
  by_contra ne
  exact disjoint_left.mp (pw _ (mem_univ _) i (mem_univ i) ne) (Classical.choose_spec h) hx
