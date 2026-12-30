import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapPlateauCut
import AFTD.Kb.Tcs.KneserOverlapPlateauRatio

/-!
# kneser_overlap_plateau_strict

Topic: combinatorics   Node: b50cdbad1390

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two opposite changes on a constant threshold component. The rank restriction was tested in experiment 94471.

Let C be inclusion convex with an element of size at most K. Every member has size between K−q and K+s−2 in integer arithmetic, where s≥2. For each trace give the two tags total ranks r=|T| and |T|+1. All are sources. Eligible targets in C are downward closed at each tag. Give sources weight C(q,K−r) and targets C(q,K+s−r), zero outside the binomial range. Suppose every upward closed part of C has source mass at most its target mass. After decreasing both indices by one the total source mass is strictly smaller than the target mass.
-/

open Finset in
theorem kneser_overlap_plateau_strict {h q s K : ℕ} (hs : 2 ≤ s)
    (C : Finset (Finset (Fin h)))
    (cv : ∀ T ∈ C, ∀ U ∈ C, ∀ V, T ⊆ V → V ⊆ U → V ∈ C)
    (active : ∃ T ∈ C, T.card ≤ K)
    (inner : ∀ T ∈ C, K ≤ T.card+q ∧ T.card+2 ≤ K+s)
    (E : Finset (Finset (Fin h) × Fin 2))
    (eligible : ∀ p ∈ E, p.1 ∈ C)
    (down : ∀ p ∈ E, ∀ T ∈ C, T ⊆ p.1 → (T,p.2) ∈ E) :
    let S := C ×ˢ (univ : Finset (Fin 2))
    let r (p : Finset (Fin h) × Fin 2) := p.1.card + p.2.val
    let w (t : ℕ) (p : Finset (Fin h) × Fin 2) :=
      if r p ≤ t then q.choose (t-r p) else 0
    (∀ U ⊆ C, (∀ T ∈ U, ∀ V ∈ C, T ⊆ V → V ∈ U) →
      (∑ p ∈ S, if p.1 ∈ U then w K p else 0) ≤
        ∑ p ∈ E, if p.1 ∈ U then w (K+s) p else 0) →
    (∑ p ∈ S, if r p < K then q.choose (K-1-r p) else 0) <
      ∑ p ∈ E, w (K+s-1) p := by
  classical
  intro S r w hall
  let α := Finset (Fin h) × Fin 2
  let A := S.filter fun x => r x ≤ K
  let B := E.filter fun y => K+s ≤ r y+q
  let u (x : α) := K-r x
  let v (y : α) := K+s-r y
  have low (x) (hx : x ∈ A) : x.1 ∈ C ∧ r x ≤ K ∧ u x ≤ q := by
    obtain ⟨hx,le⟩ := mem_filter.mp hx
    have c := (mem_product.mp hx).1
    have := (inner _ c).1
    exact ⟨c,le,by unfold u r; omega⟩
  have high (y) (hy : y ∈ B) : y ∈ E ∧ y.1 ∈ C ∧ r y < K+s ∧ v y ≤ q := by
    obtain ⟨hy,le⟩ := mem_filter.mp hy
    have c := eligible _ hy
    have := (inner _ c).2
    exact ⟨hy,c,by unfold r; omega,by unfold v; omega⟩
  have upward (U : Finset (Finset (Fin h))) (hc : U ⊆ C)
      (hu : ∀ T ∈ U, ∀ V ∈ C, T ⊆ V → V ∈ U) :
      (∑ x ∈ A, if x.1 ∈ U then q.choose (u x) else 0) ≤
        ∑ y ∈ B, if y.1 ∈ U then q.choose (v y) else 0 := by
    have h := hall U hc hu
    unfold A B
    rw [sum_filter,sum_filter]
    refine le_trans ?_ (h.trans ?_)
    · apply sum_le_sum
      intro x hx
      unfold w u
      split_ifs <;> omega
    · apply sum_le_sum
      intro y hy
      have := (inner _ (eligible y hy)).2
      have le : r y < K+s := by unfold r; omega
      by_cases lt : K+s ≤ r y+q
      · simp only [w,v,if_pos lt,if_pos le.le]
        exact le_rfl
      have eq := Nat.choose_eq_zero_of_lt (by omega : q < K+s-r y)
      simp [w,lt,eq]
  let rel (x y : α) := x.1 ⊆ y.1 ∧ r y ≤ r x+s
  have budget : ∀ X ⊆ A, ∀ Y ⊆ B, (∀ x ∈ X, ∀ y ∈ Y, ¬rel x y) →
      (∑ x ∈ X, q.choose (u x)) + (∑ y ∈ Y, q.choose (v y)) ≤ ∑ y ∈ B, q.choose (v y) := by
    have cut := kneser_overlap_plateau_cut (s := s) (by omega) C A B
      (fun x => q.choose (u x)) (fun y => q.choose (v y))
      (fun x hx => Nat.choose_pos (low x hx).2.2) (fun x hx => (low x hx).1) upward
    intro X xs Y yt no
    refine cut ?_ ?_ X xs Y yt ?_
    · intro x hx y hy sub gap i iy ix
      change r x+s < r y at gap
      obtain ⟨xc,rx,_⟩ := low x hx
      obtain ⟨ye,yc,ry,_⟩ := high y hy
      have xc' := cv _ xc _ yc _ (subset_insert i _) (insert_subset iy sub)
      have yc' := cv _ xc _ yc _ (subset_erase.mpr ⟨sub,ix⟩) (erase_subset _ _)
      constructor
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨xc',mem_univ _⟩,?_⟩
        show (insert i x.1).card + x.2.val ≤ K
        rw [card_insert_of_notMem ix]
        unfold r at gap ry
        omega
      · refine mem_filter.mpr ⟨down y ye _ yc' (erase_subset _ _),?_⟩
        show K+s ≤ (y.1.erase i).card + y.2.val+q
        rw [card_erase_of_mem iy]
        have := (inner _ xc).1
        unfold r at gap
        omega
    · intro i x hx ix _ y hy iy _ gap
      have equ : u (insert i x.1,x.2) = v y := by
        change r y = r x+s+1 at gap
        change K-((insert i x.1).card+x.2.val) = v y
        rw [card_insert_of_notMem ix]
        unfold v r
        unfold r at gap
        omega
      have eqv : v (y.1.erase i,y.2) = u x := by
        change r y = r x+s+1 at gap
        change K+s-((y.1.erase i).card + y.2.val) = u x
        rw [card_erase_of_mem iy]
        have := card_pos.mpr ⟨i,iy⟩
        unfold u r
        unfold r at gap
        omega
      rw [equ,eqv,mul_comm]
    · exact fun x hx y hy sub => lt_of_not_ge (fun le => no x hx y hy ⟨sub,le⟩)
  have strict : ∃ x ∈ A, ∀ y ∈ B, rel x y → u x < v y := by
    obtain ⟨T,ht,top⟩ := exists_max_image (C.filter (fun T => T.card ≤ K)) card
      (by obtain ⟨T,hT,sz⟩ := active; exact ⟨T,mem_filter.mpr ⟨hT,sz⟩⟩)
    obtain ⟨tc,le⟩ := mem_filter.mp ht
    refine ⟨(T,0),mem_filter.mpr ⟨mem_product.mpr ⟨tc,mem_univ _⟩,by simpa [r] using le⟩,?_⟩
    intro y hy hr
    have sub : T ⊆ y.1 := hr.1
    obtain ⟨ye,yc,ry,_⟩ := high y hy
    by_cases eq : T.card = K
    · change K-(T.card+0) < K+s-r y
      omega
    have same : y.1 ⊆ T := by
      by_contra h
      obtain ⟨i,iy,it⟩ := not_subset.mp h
      have mem := cv _ tc _ yc _ (subset_insert i _) (insert_subset iy sub)
      have := top _ (mem_filter.mpr ⟨mem,by rw [card_insert_of_notMem it]; omega⟩)
      rw [card_insert_of_notMem it] at this
      omega
    have := card_le_card same
    change K-(T.card+0) < K+s-(y.1.card+y.2.val)
    omega
  have h := kneser_overlap_plateau_ratio (q := q) A B u v
    (fun x hx => (low x hx).2.2) (fun y hy => (high y hy).2.2.2)
    rel budget (by
      intro x hx y hy hr
      have := hr.2
      unfold u v
      omega) strict
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h ?_)
  · unfold A
    rw [sum_filter]
    apply sum_le_sum
    intro x hx
    unfold u
    rw [show K-r x-1 = K-1-r x by omega]
    split_ifs <;> omega
  · unfold B
    rw [sum_filter]
    apply sum_le_sum
    intro y hy
    unfold w v
    rw [show K+s-r y-1 = K+s-1-r y by omega]
    split_ifs <;> omega
