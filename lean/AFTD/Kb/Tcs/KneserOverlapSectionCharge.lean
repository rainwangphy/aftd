import AFTD.Prelude
import AFTD.Kb.Tcs.KneserTailSectionMixture
import AFTD.Kb.Tcs.KneserTailStarSize

/-!
# kneser_overlap_section_charge

Topic: combinatorics   Node: 5aded67fc163

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. One marked color against arbitrary cross-intersecting tail sections. Experiments 94703 and 94723.

Let U be a finite set of natural numbers with |U|+r=2k+s for natural k,r,s and r positive. Let D be a down-set of finite sets of natural numbers. For A in D, let F(A) be a family of subsets T of Fin r with |A|+|T|=k. Assume F(A),F(B) are cross-intersecting whenever A,B belong to D and |A∪B|+s≥|U|. Put v(j)=binomial(r−1,k−j) for j≤k, zero otherwise, and z(j)=binomial(r−1,k−j−1) for j<k, zero otherwise. There exist subfamilies X,Y of D such that X is a down-set, |A∪B|+s<|U| for all A,B in X, every B in Y satisfies |B|+s≤|U|, and Y contains every B in D disjoint from some A in X with |A|+|B|+s=|U|. The sum of |F(A)| over D plus the sum of z(|B|) over Y is at most the sum of z(|A|) over D plus the sum of v(|A|) over X.
-/

open Finset in
theorem kneser_overlap_section_charge (U : Finset ℕ) {k r s : ℕ} (hr : 0 < r)
    (size : U.card+r = 2*k+s) (D : Finset (Finset ℕ))
    (down : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D)
    (F : Finset ℕ → Finset (Finset (Fin r)))
    (hf : ∀ A ∈ D, ∀ T ∈ F A, A.card+T.card = k)
    (cross : ∀ A ∈ D, ∀ B ∈ D, U.card ≤ (A ∪ B).card+s →
      ∀ P ∈ F A, ∀ Q ∈ F B, ¬ Disjoint P Q) :
    let v (j) := if j ≤ k then (r-1).choose (k-j) else 0
    let z (j) := if j < k then (r-1).choose (k-j-1) else 0
    ∃ X ⊆ D, ∃ Y ⊆ D,
      (∀ A ∈ X, ∀ B ⊆ A, B ∈ X) ∧
      (∀ A ∈ X, ∀ B ∈ X, (A ∪ B).card+s < U.card) ∧
      (∀ B ∈ Y, B.card+s ≤ U.card) ∧
      (∀ A ∈ X, ∀ B ∈ D, Disjoint A B → A.card+B.card+s = U.card → B ∈ Y) ∧
      (∑ A ∈ D, (F A).card) + (∑ B ∈ Y, z B.card) ≤
        (∑ A ∈ D, z A.card) + ∑ A ∈ X, v A.card := by
  classical
  intro v z
  let y : Fin r := ⟨0,hr⟩
  let E (A B : Finset ℕ) := A ∈ D ∧ B ∈ D ∧ U.card ≤ (A ∪ B).card+s
  let L (A : Finset ℕ) := k-A.card
  let W (A : Finset ℕ) := if A ∈ D then F A else ∅
  let c (A : Finset ℕ) := if A.card ≤ k then 1 else 0
  have uniform (A) : (W A : Set (Finset (Fin r))).Sized (L A) := by
    intro T h
    change T ∈ W A at h
    by_cases d : A ∈ D
    · have m : T ∈ F A := by simpa only [W,if_pos d] using h
      have := hf A d T m
      unfold L
      omega
    simp [W,d] at h
  have ok (A B) (e : E A B) : ∀ P ∈ W A, ∀ Q ∈ W B, ¬ Disjoint P Q := by
    simpa only [W,if_pos e.1,if_pos e.2.1] using cross A e.1 B e.2.1 e.2.2
  obtain ⟨M,Z,hM,form,meet,avg⟩ := kneser_tail_section_mixture y E L W uniform ok
  have av : (∑ _i ∈ range M, ∑ A ∈ D, (F A).card) =
      ∑ i ∈ range M, ∑ A ∈ D, c A * (Z i A).card := by
    rw [sum_const,card_range,smul_eq_mul,mul_sum,sum_comm]
    apply sum_congr rfl
    intro A a
    rw [← mul_sum,avg,show W A = F A by simp [W,a]]
    by_cases l : A.card ≤ k
    · simp [c,l]
    have em : F A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T h
      have := hf A a T h
      omega
    simp [em]
  obtain ⟨i,hi,best⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hM.ne') av.le
  have mem := mem_range.mp hi
  let G := Z i
  let all (A : Finset ℕ) := (univ : Finset (Fin r)).powersetCard (L A)
  let P := D.filter fun A => A.card ≤ k ∧ L A < r ∧ G A = all A
  let X := D.filter fun A => ∃ B ∈ P, A ⊆ B
  let Y := D.filter fun B => B.card+s ≤ U.card ∧ ∃ A ∈ P, U.card ≤ (A ∪ B).card+s
  have force (A) (a : A ∈ P) (B) (b : B ∈ D) (bn : B.card ≤ k)
      (le : U.card ≤ (A ∪ B).card+s) : G B = ∅ := by
    obtain ⟨u,h,_,e⟩ := mem_filter.mp a
    have cap := card_union_le A B
    apply eq_empty_iff_forall_notMem.mpr
    intro Q q
    have sq : Q.card = L B := by
      have p : Q ∈ all B := by
        rcases form i mem B with w|w|w
        · rw [show G B = ∅ from w] at q
          exact (notMem_empty _ q).elim
        · rw [show G B = _ from w] at q
          exact (mem_filter.mp q).1
        rwa [show G B = all B from w] at q
      exact (mem_powersetCard.mp p).2
    have room : L A ≤ ((univ : Finset (Fin r)) \ Q).card := by
      rw [card_sdiff_of_subset (subset_univ Q),card_univ,Fintype.card_fin,sq]
      unfold L
      omega
    obtain ⟨T,t,z⟩ := exists_subset_card_eq room
    have tm : T ∈ G A := e.symm ▸ (show T ∈ all A from
      mem_powersetCard.mpr ⟨subset_univ _,z⟩)
    exact meet i mem A B ⟨u,b,le⟩ T tm Q q
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp (t h)).2)
  have inc (A) (a : A ∈ P) : A ∈ X :=
    mem_filter.mpr ⟨(mem_filter.mp a).1,A,a,Subset.rfl⟩
  have bad (A) (a : A ∈ P) (B) (b : B ∈ P) : (A ∪ B).card+s < U.card := by
    by_contra! no
    obtain ⟨q,w,h,e⟩ := mem_filter.mp b
    have emp := force A a B q w no
    have size : (G B).card = r.choose (L B) := by
      rw [e]
      simp [all]
    rw [emp,card_empty] at size
    exact (Nat.choose_pos h.le).ne' size.symm
  have bound (A) (a : A ∈ D) : c A * (G A).card + (if A ∈ Y then z A.card else 0) ≤
      z A.card + (if A ∈ X then v A.card else 0) := by
    by_cases l : A.card ≤ k
    case neg => simp [c,z,l,show ¬A.card < k by omega]
    rw [show c A = 1 by simp [c,l],one_mul]
    by_cases yes : A ∈ Y
    · obtain ⟨_,_,B,b,u⟩ := mem_filter.mp yes
      rw [force B b A a l u,card_empty,if_pos yes]
      omega
    rw [if_neg yes,add_zero]
    have eq : (all A).card = r.choose (L A) := by simp [all]
    have val : r.choose (L A) = z A.card + v A.card := by
      unfold z v L
      rw [if_pos l]
      split
      next g =>
        have hc := Nat.choose_succ_succ' (r-1) (k-A.card-1)
        rw [Nat.sub_add_cancel hr,Nat.sub_add_cancel (show 1 ≤ k-A.card by omega)] at hc
        exact hc
      next g => simp [show k-A.card = 0 by omega]
    rcases form i mem A with e|e|e
    · rw [show G A = ∅ from e,card_empty]
      omega
    · have sz := kneser_tail_star_size y (L A)
      rw [show G A = _ from e]
      have vu : v A.card = (r-1).choose (L A) := if_pos l
      omega
    rw [show G A = all A from e,eq,val]
    by_cases sm : L A < r
    · rw [if_pos (inc A (mem_filter.mpr ⟨a,l,sm,e⟩))]
    have zero : v A.card = 0 := by
      rw [show v A.card = (r-1).choose (L A) from if_pos l]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [zero]
    omega
  refine ⟨X,filter_subset _ _,Y,filter_subset _ _,?_,?_,?_,?_,?_⟩
  · intro A a B h
    obtain ⟨u,T,t,q⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨down A u B h,T,t,h.trans q⟩
  · intro A a B b
    obtain ⟨_,T,t,g⟩ := mem_filter.mp a
    obtain ⟨_,S,u,h⟩ := mem_filter.mp b
    have := bad T t S u
    have := card_le_card (union_subset_union g h)
    omega
  · exact fun _ h => (mem_filter.mp h).2.1
  · intro A a B b d e
    obtain ⟨_,T,t,g⟩ := mem_filter.mp a
    have l := card_le_card (union_subset_union g (Subset.refl B))
    rw [card_union_of_disjoint d] at l
    exact mem_filter.mpr ⟨b,by omega,T,t,by omega⟩
  · have h := sum_le_sum bound
    rw [sum_add_distrib,sum_add_distrib,← sum_filter (fun A => A ∈ Y) (fun A => z A.card),
      ← sum_filter (fun A => A ∈ X) (fun A => v A.card)] at h
    have ye : D.filter (fun A => A ∈ Y) = Y := by ext A; simp [Y]
    have xe : D.filter (fun A => A ∈ X) = X := by ext A; simp [X]
    rw [ye,xe] at h
    exact (Nat.add_le_add_right best _).trans h
