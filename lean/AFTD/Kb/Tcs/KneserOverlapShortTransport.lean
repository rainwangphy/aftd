import AFTD.Prelude

/-!
# kneser_overlap_short_transport

Topic: combinatorics   Node: ff733b689a64

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Rank restriction for the optimality test on one overlap plateau. Experiment 94471.

On two finite sets S,T of tagged subsets of an h-set give positive integer weights a on S and natural weights b on T. Each tag is 0 or 1. The rank r is subset size plus tag. Horizontal comparison ignores tags. Fix s≥1. For a comparable pair x,y of gap r(y)−r(x)>s, adding any missing bit of y to x and deleting the same bit from y must stay in S,T respectively. At gap s+1, for any x,y even incomparable, if a horizontal bit i can be so moved within the supports assume a(x)b(y) ≤ a(x+i)b(y−i). Then every pair of subfamilies avoiding comparisons of gap ≤s can be replaced without decreasing total weight by a pair avoiding all comparisons.
-/

open Finset in
theorem kneser_overlap_short_transport {h s : ℕ} (hs : 1 ≤ s)
    (S T : Finset (Finset (Fin h) × Fin 2))
    (a b : Finset (Fin h) × Fin 2 → ℕ) (pa : ∀ x ∈ S, 0 < a x) :
    let r (x : Finset (Fin h) × Fin 2) := x.1.card + x.2.val
    let up (i : Fin h) (x : Finset (Fin h) × Fin 2) := (insert i x.1,x.2)
    let dn (i : Fin h) (y : Finset (Fin h) × Fin 2) := (y.1.erase i,y.2)
    (∀ x ∈ S, ∀ y ∈ T, x.1 ⊆ y.1 → r x+s < r y →
      ∀ i ∈ y.1, i ∉ x.1 → up i x ∈ S ∧ dn i y ∈ T) →
    (∀ i, ∀ x ∈ S, i ∉ x.1 → up i x ∈ S →
      ∀ y ∈ T, i ∈ y.1 → dn i y ∈ T → r y = r x+s+1 →
        a x * b y ≤ a (up i x) * b (dn i y)) →
    ∀ X ⊆ S, ∀ Y ⊆ T, (∀ x ∈ X, ∀ y ∈ Y, x.1 ⊆ y.1 → r x+s < r y) →
      ∃ U ⊆ S, ∃ V ⊆ T, (∀ x ∈ U, ∀ y ∈ V, ¬x.1 ⊆ y.1) ∧
        (∑ x ∈ X, a x) + (∑ y ∈ Y, b y) ≤ (∑ x ∈ U, a x) + ∑ y ∈ V, b y := by
  classical
  intro r up dn closed scale X Xs Y Yt short
  let z := Finset (Fin h) × Fin 2
  let legal (U V : Finset z) := ∀ x ∈ U, ∀ y ∈ V, x.1 ⊆ y.1 → r x+s < r y
  let pool := (S.powerset ×ˢ T.powerset).filter fun w => legal w.1 w.2
  let score (w : Finset z × Finset z) := (∑ x ∈ w.1, a x) + ∑ y ∈ w.2, b y
  have mem (U V : Finset z) :
      (U,V) ∈ pool ↔ U ⊆ S ∧ V ⊆ T ∧ legal U V := by
    simp [pool,and_assoc]
  have init := (mem X Y).mpr ⟨Xs,Yt,short⟩
  obtain ⟨w,hw,mw⟩ := exists_max_image pool score ⟨_,init⟩
  obtain ⟨⟨U,V⟩,hopt,tie⟩ := exists_max_image
    (pool.filter fun v => score v = score w) (fun v => v.1.card)
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨hUV,eq⟩ := mem_filter.mp hopt
  obtain ⟨us,vt,ok⟩ := (mem U V).mp hUV
  have best (M N : Finset z) (ma : M ⊆ S) (nb : N ⊆ T) (h : legal M N) :
      score (M,N) ≤ score (U,V) := by
    rw [eq]
    exact mw _ ((mem M N).mpr ⟨ma,nb,h⟩)
  refine ⟨U,us,V,vt,?_,best X Y Xs Yt short⟩
  intro x0 hx0 y0 hy0 sub0
  obtain ⟨x,hx,mx⟩ := exists_max_image (U.filter fun x => x.1 ⊆ y0.1) r
    ⟨x0,mem_filter.mpr ⟨hx0,sub0⟩⟩
  obtain ⟨xu,sub⟩ := mem_filter.mp hx
  have gap := ok x xu y0 hy0 sub
  have ns : ¬ y0.1 ⊆ x.1 := by
    intro op
    have e := card_le_card op
    have := y0.2.isLt
    unfold r at gap
    omega
  obtain ⟨i,iy,ix⟩ := not_subset.mp ns
  have upcard (u : z) (h : i ∉ u.1) : r (up i u) = r u+1 := by
    simp only [r,up,card_insert_of_notMem h]
    omega
  have dncard (v : z) (h : i ∈ v.1) : r (dn i v)+1 = r v := by
    have e := card_erase_add_one h
    simp only [r,dn]
    omega
  let A := U.filter fun u => r u = r x ∧ i ∉ u.1 ∧ up i u ∈ S ∧ up i u ∉ U
  let D := V.filter fun v => r v = r x+s+1 ∧ i ∈ v.1 ∧ dn i v ∈ T ∧ dn i v ∉ V
  let B := A.image (up i)
  let E := D.image (dn i)
  have xa : x ∈ A := by
    refine mem_filter.mpr ⟨xu,rfl,ix,(closed x (us xu) y0 (vt hy0) sub gap i iy ix).1,?_⟩
    intro h
    have l := mx (up i x) (mem_filter.mpr ⟨h,insert_subset iy sub⟩)
    rw [upcard x ix] at l
    omega
  have au : A ⊆ U := filter_subset _ _
  have dv : D ⊆ V := filter_subset _ _
  have bs : B ⊆ S := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hu).2.2.2.1
  have et : E ⊆ T := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hv).2.2.2.1
  have ub : Disjoint U B := by
    rw [disjoint_left]
    intro y hu hy
    obtain ⟨u,h,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp h).2.2.2.2 hu
  have ve : Disjoint V E := by
    rw [disjoint_left]
    intro y hv hy
    obtain ⟨v,h,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp h).2.2.2.2 hv
  have left : legal (U ∪ B) (V \ D) := by
    intro t ht v hv sub
    obtain ⟨hv,nd⟩ := mem_sdiff.mp hv
    rcases mem_union.mp ht with hu|hb
    · exact ok t hu v hv sub
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    obtain ⟨hu,er,nu,_⟩ := mem_filter.mp hu
    obtain ⟨im,sm⟩ := insert_subset_iff.mp sub
    have l := ok u hu v hv sm
    have cl := (closed u (us hu) v (vt hv) sm l i im nu).2
    have ru := upcard u nu
    have rv := dncard v im
    by_contra ng
    refine nd (mem_filter.mpr ⟨hv,by omega,im,cl,?_⟩)
    intro h
    have small := ok u hu (dn i v) h (subset_erase.mpr ⟨sm,nu⟩)
    omega
  have right : legal (U \ A) (V ∪ E) := by
    intro u hu t ht sub
    obtain ⟨hu,na⟩ := mem_sdiff.mp hu
    rcases mem_union.mp ht with hv|he
    · exact ok u hu t hv sub
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨hv,er,im,_⟩ := mem_filter.mp hv
    obtain ⟨sm,nu⟩ := subset_erase.mp sub
    have l := ok u hu v hv sm
    have cl := (closed u (us hu) v (vt hv) sm l i im nu).1
    have ru := upcard u nu
    have rv := dncard v im
    by_contra ng
    refine na (mem_filter.mpr ⟨hu,by omega,nu,cl,?_⟩)
    intro h
    have small := ok (up i u) h v hv (insert_subset im sm)
    omega
  have strict : score (U ∪ B,V \ D) < score (U,V) := by
    have h₁ := union_subset us bs
    have h₂ := Subset.trans (sdiff_subset : V \ D ⊆ V) vt
    apply lt_of_le_of_ne (best _ _ h₁ h₂ left)
    intro hh
    have e := tie (U ∪ B,V \ D)
      (mem_filter.mpr ⟨(mem _ _).mpr ⟨h₁,h₂,left⟩,hh.trans eq⟩)
    change (U ∪ B).card ≤ U.card at e
    rw [card_union_of_disjoint ub] at e
    have bp : 0 < B.card := card_pos.mpr ⟨up i x,mem_image_of_mem _ xa⟩
    omega
  have weak := best _ _ (Subset.trans (sdiff_subset : U \ A ⊆ U) us)
    (union_subset vt et) right
  simp only [score,sum_union ub,sum_union ve] at strict weak
  have cut₁ := sum_sdiff au (f := a)
  have cut₂ := sum_sdiff dv (f := b)
  have aux (u v g k m n l p : ℕ)
      (ss : u+g+k < u+v) (ww : m+(v+n) ≤ u+v)
      (c₁ : m+l=u) (c₂ : k+p=v) : n ≤ l ∧ g < p := by omega
  obtain ⟨lh,rh⟩ := aux _ _ _ _ _ _ _ _ strict weak cut₁ cut₂
  have ia : Set.InjOn (up i) A := by
    have undo (u) (hu : u ∈ A) : dn i (up i u) = u := by
      have e := (mem_filter.mp hu).2.2.1
      simp [up,dn,e]
    intro u hu v hv h
    exact (undo u hu).symm.trans ((congrArg (dn i) h).trans (undo v hv))
  have idn : Set.InjOn (dn i) D := by
    have undo (v) (hv : v ∈ D) : up i (dn i v) = v := by
      have e := (mem_filter.mp hv).2.2.1
      simp [up,dn,e]
    intro u hu v hv h
    exact (undo u hu).symm.trans ((congrArg (up i) h).trans (undo v hv))
  have product : (∑ u ∈ A, a u) * (∑ v ∈ D, b v) ≤
      (∑ u ∈ B, a u) * (∑ v ∈ E, b v) := by
    unfold B E
    rw [sum_image ia,sum_image idn,sum_mul,sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hu,er,nu,ux,_⟩ := mem_filter.mp hu
    obtain ⟨hv,es,im,vy,_⟩ := mem_filter.mp hv
    exact scale i u (us hu) nu ux v (vt hv) im vy (by omega)
  have pos : 0 < ∑ u ∈ A, a u :=
    sum_pos (fun u hu => pa u (us (au hu))) ⟨x,xa⟩
  refine (not_lt_of_ge product) (lt_of_le_of_lt (Nat.mul_le_mul_left _ lh) ?_)
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_pos_left rh pos
