import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapMonotoneMixture
import AFTD.Kb.Tcs.KneserTailStarSize

/-!
# kneser_overlap_projected_shadow

Topic: combinatorics   Node: 20a570712c0e

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Fixed section weights from the projection of kneser_overlap_prefix_energy.

Let W have 2k+1 elements. Index all subsets A of W of size k+r for ranks r from zero to m, allowing repetitions, with a family of r-subsets of Fin m at each index. Require cross-intersection when the two indices cover W and upward propagation to all supersets in the target rank whenever A increases by inclusion or along a prescribed relation L respecting ranks. Give each member at index i weight w(i) and each full section a further bonus b(i), all nonnegative integers. Then some upward closed m-intersecting set of indices B contains every original full index and attains at least this score under the following rule. Pay full size and bonus on B, zero on any index meeting some member of B in fewer than m points, and star size elsewhere. Here m is positive and the star is on one fixed early point.
-/

namespace KneserBlockProjection
open Finset
variable {ι : Type*} {k m : ℕ} {W : Finset ℕ} {A : ι → Finset ℕ}
  {r : ι → ℕ} {F : ι → Finset (Finset (Fin m))}

theorem cut (cw : W.card = 2*k+1) (sub : ∀ i, A i ⊆ W)
    (ca : ∀ i, (A i).card = k + r i) (i j : ι) :
    r i + r j ≤ (A i ∩ A j).card + 1 := by
  have h := card_le_card (union_subset (sub i) (sub j))
  have := card_union_add_card_inter (A i) (A j)
  have h1 := ca i
  have h2 := ca j
  omega

theorem lift (cw : W.card = 2*k+1) (sub : ∀ i, A i ⊆ W)
    (ca : ∀ i, (A i).card = k + r i)
    (allA : ∀ Z ⊆ W, k ≤ Z.card → Z.card ≤ k+m → ∃ i, A i = Z)
    (hf : ∀ i, (F i : Set (Finset (Fin m))).Sized (r i))
    (meet : ∀ i j, A i ∪ A j = W → ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y)
    (up : ∀ i j, A i ⊆ A j → ∀ X ∈ F i, ∀ Y : Finset (Fin m),
      Y.card = r j → X ⊆ Y → Y ∈ F j)
    (i j : ι) (small : (A i ∩ A j).card < m)
    (X : Finset (Fin m)) (hx : X ∈ F i) (Y : Finset (Fin m)) (hy : Y ∈ F j) :
    ¬Disjoint X Y := by
  intro d
  let Z := A i ∪ (W \ A j)
  have subZ : Z ⊆ W := union_subset (sub i) sdiff_subset
  have iz : A i ⊆ Z := subset_union_left
  have eq : Z ∪ A j = W := by
    apply Subset.antisymm (union_subset subZ (sub j))
    intro u hu
    by_cases hj : u ∈ A j
    · exact mem_union_right _ hj
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hu,hj⟩))
  have ie : Z ∩ A j = A i ∩ A j := by ext u; simp [Z]; tauto
  have c := card_union_add_card_inter Z (A j)
  rw [eq,ie,cw,ca] at c
  have ge := card_le_card iz
  rw [ca] at ge
  obtain ⟨l,hl⟩ := allA Z subZ (by omega) (by omega)
  have sz := ca l
  rw [hl] at sz
  have room : r l ≤ Yᶜ.card := by
    rw [card_compl,Fintype.card_fin,hf j hy]
    omega
  obtain ⟨P,xp,py,pc⟩ := exists_subsuperset_card_eq (subset_compl_iff_disjoint_right.mpr d)
    (show X.card ≤ r l by rw [hf i hx]; omega) room
  exact meet l j (by rwa [hl]) P (up i l (by rwa [hl]) X hx P pc xp) Y hy
    (subset_compl_iff_disjoint_right.mp py)

end KneserBlockProjection

open Finset in
theorem kneser_overlap_projected_shadow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k m : ℕ} (p : Fin m) (W : Finset ℕ) (A : ι → Finset ℕ)
    (r w bonus : ι → ℕ) (F : ι → Finset (Finset (Fin m))) (L : ι → ι → Prop)
    (cw : W.card = 2*k+1) (sub : ∀ i, A i ⊆ W)
    (ca : ∀ i, (A i).card = k + r i) (hr : ∀ i, r i ≤ m)
    (allA : ∀ Z ⊆ W, k ≤ Z.card → Z.card ≤ k+m → ∃ i, A i = Z)
    (hf : ∀ i, (F i : Set (Finset (Fin m))).Sized (r i))
    (meet : ∀ i j, A i ∪ A j = W → ∀ X ∈ F i, ∀ Y ∈ F j, ¬Disjoint X Y)
    (ord : ∀ i j, L i j → r i ≤ r j)
    (up : ∀ i j, A i ⊆ A j ∨ L i j → ∀ X ∈ F i, ∀ Y : Finset (Fin m),
      Y.card = r j → X ⊆ Y → Y ∈ F j) :
    let U := fun i => powersetCard (r i) (univ : Finset (Fin m))
    ∃ B : Finset ι,
      (∀ i ∈ B, ∀ j ∈ B, m ≤ (A i ∩ A j).card) ∧
      (∀ i ∈ B, ∀ j, A i ⊆ A j ∨ L i j → j ∈ B) ∧
      (∀ i, F i = U i → i ∈ B) ∧
      (∑ i, (w i * (F i).card + if F i = U i then bonus i else 0)) ≤
        ∑ i, if i ∈ B then w i * m.choose (r i) + bonus i
          else if ∃ j ∈ B, (A i ∩ A j).card < m then 0
          else w i * (m.choose (r i) - (m-1).choose (r i)) := by
  classical
  intro U
  let E (i j : ι) := (A i ∩ A j).card < m
  let R (i j : ι) := A i ⊆ A j ∨ L i j
  have cut := KneserBlockProjection.lift cw sub ca allA hf meet
    (fun i j h => up i j (.inl h))
  obtain ⟨M,D,pm,shape,cross,mono,fix,av⟩ :=
    kneser_overlap_monotone_mixture p E R r F hr hf cut up
  have avg : (∑ _t ∈ range M, ∑ i, w i * (F i).card) =
      ∑ t ∈ range M, ∑ i, w i * (D t i).card := by
    rw [sum_const,card_range,smul_eq_mul,mul_sum,sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,av,mul_left_comm]
  obtain ⟨t,ht,win⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr pm.ne') avg.le
  have live := mem_range.mp ht
  let B := univ.filter (fun i => D t i = U i)
  have full (i : ι) : i ∈ B ↔ D t i = U i := by simp [B]
  have fixed (i : ι) (e : F i = U i) : i ∈ B :=
    (full i).mpr ((fix t live i (.inr e)).trans e)
  have lim (i : ι) : D t i ⊆ U i := by
    rcases shape t live i with e|e|e <;> rw [e]
    · exact empty_subset _
    · exact filter_subset _ _
  have zero (i j : ι) (hj : j ∈ B) (e : E i j) : D t i = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro X hx
    have room : r j ≤ Xᶜ.card := by
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp (lim i hx)).2]
      have := KneserBlockProjection.cut cw sub ca i j
      unfold E at e
      omega
    obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq room
    have h : Y ∈ D t j := by
      rw [(full j).mp hj]
      exact mem_powersetCard.mpr ⟨subset_univ _,cy⟩
    exact cross t live i j e X hx Y h (subset_compl_iff_disjoint_right.mp hy).symm
  have total (i : ι) : (U i).card = m.choose (r i) := by
    unfold U
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  refine ⟨B,?_,?_,fixed,?_⟩
  · intro i hi j hj
    by_contra! e
    have z := zero i j hj e
    rw [(full i).mp hi] at z
    have h := total i
    rw [z,card_empty] at h
    exact (Nat.choose_pos (hr i)).ne h
  · intro i hi j rel
    have le : r i ≤ r j := by
      rcases rel with h|h
      · have a := card_le_card h
        rw [ca,ca] at a
        omega
      exact ord i j h
    apply (full j).mpr
    apply Subset.antisymm (lim j)
    intro Y hy
    have y := (mem_powersetCard.mp hy).2
    obtain ⟨X,x,sz⟩ := exists_subset_card_eq (show r i ≤ Y.card by omega)
    apply mono t live i j rel X _ Y y x
    rw [(full i).mp hi]
    exact mem_powersetCard.mpr ⟨subset_univ _,sz⟩
  rw [sum_add_distrib]
  refine le_trans (Nat.add_le_add_right win _) ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ B
  · rw [if_pos h,(full i).mp h,total]
    split <;> omega
  rw [if_neg h,if_neg (show F i ≠ U i from fun e => h (fixed i e)),add_zero]
  split
  next e =>
    obtain ⟨j,hj,z⟩ := e
    rw [zero i j hj z,card_empty,mul_zero]
  next _ =>
    apply Nat.mul_le_mul_left
    rcases shape t live i with e|e|e
    · rw [e,card_empty]; omega
    · rw [e]
      have := kneser_tail_star_size p (r i)
      omega
    exact (h ((full i).mpr e)).elim
