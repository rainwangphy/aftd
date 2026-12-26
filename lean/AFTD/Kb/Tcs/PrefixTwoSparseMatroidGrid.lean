import AFTD.Prelude

/-!
# prefix_two_sparse_matroid_grid

Topic: combinatorics   Node: e549383fc8a1

Provenance: original. Related work: OP-4561, IN-2865. One-sided intervals in arXiv:2202.02217 section 4, the strategy limitation of its section 5, and arXiv:2608.13983 on matroid-constrained discrepancy. Here the matroid itself can be chosen, and the proposed local guarantee is required for every independent set. See experiment 80843.

For every natural number m greater than zero, let r be a real-valued function on finite sets of pairs of natural numbers. Its value at the empty set is zero. Inserting an element raises the value by zero or one, and an insertion that gives zero increase for a set gives zero increase for every superset. Every subset S of the grid {0,…,m−1} squared has r(S) at least half its cardinality. Then there are a row set A equal to all rows or one row of the grid and a set T contained in those rows of the grid with r(T) equal to its cardinality such that the signed sum over those rows of the weights (2m−1−j)/(4m), where j is the zero-based column, is at least m/12 when members of T have sign +1 and the other cells have sign −1.
-/

open Finset
private theorem pg_spanned {α : Type} [DecidableEq α] (r : Finset α → ℝ)
    (hc : ∀ S T, S ⊆ T → ∀ x, r (insert x S) = r S → r (insert x T) = r T)
    (S T : Finset α) (h : ∀ x ∈ T, r (insert x S) = r S) :
    r (S ∪ T) = r S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T _ ih =>
    rw [union_insert,hc S _ subset_union_left _ (h x (mem_insert_self _ _))]
    exact ih (fun y hy => h y (mem_insert_of_mem hy))

private theorem pg_aug {α : Type} [DecidableEq α] (r : Finset α → ℝ)
    (hb : ∀ S x, r (insert x S) = r S ∨ r (insert x S) = r S + 1)
    (hc : ∀ S T, S ⊆ T → ∀ x, r (insert x S) = r S → r (insert x T) = r T)
    (T Y : Finset α) (ty : T ⊆ Y) (b : r T = T.card) :
    ∃ U ⊆ Y, T ⊆ U ∧ r U = U.card ∧ r U = r Y := by
  classical
  let D := Y.powerset.filter fun U => T ⊆ U ∧ r U = U.card
  obtain ⟨U,hU,hmax⟩ := exists_max_image D Finset.card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ty,Subset.rfl,b⟩⟩
  obtain ⟨u,v,e⟩ := mem_filter.mp hU
  have uy := mem_powerset.mp u
  refine ⟨U,uy,v,e,?_⟩
  have h (x) (hx : x ∈ Y) : r (insert x U) = r U := by
    by_cases z : x ∈ U
    · rw [insert_eq_of_mem z]
    rcases hb U x with a|a
    · exact a
    have f : insert x U ∈ D := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx uy),
        v.trans (subset_insert _ _),?_⟩
      rw [a,e,card_insert_of_notMem z,Nat.cast_add,Nat.cast_one]
    have x' := hmax _ f
    rw [card_insert_of_notMem z] at x'
    omega
  have g := pg_spanned r hc U Y h
  rw [union_eq_right.mpr uy] at g
  exact g.symm

private theorem pg_greedy {α : Type} [DecidableEq α] (r : Finset α → ℝ)
    (h0 : r ∅ = 0) (hb : ∀ S x, r (insert x S) = r S ∨ r (insert x S) = r S + 1)
    (hc : ∀ S T, S ⊆ T → ∀ x, r (insert x S) = r S → r (insert x T) = r T)
    (P : ℕ → Finset α) (mono : ∀ i j, i ≤ j → P i ⊆ P j) (n : ℕ) :
    ∃ T ⊆ P n, r T = T.card ∧ r T = r (P n) ∧
      ∀ j ≤ n, ((T ∩ P j).card:ℝ) = r (P j) := by
  induction n with
  | zero =>
    obtain ⟨U,u,_,b,v⟩ := pg_aug r hb hc ∅ (P 0) (empty_subset _) (by simpa using h0)
    refine ⟨U,u,b,v,?_⟩
    intro j hj
    rw [show j = 0 by omega,inter_eq_left.mpr u,← b,v]
  | succ n ih =>
    obtain ⟨T,t,b,v,eq⟩ := ih
    obtain ⟨U,u,tu,a,w⟩ := pg_aug r hb hc T (P (n+1)) (t.trans (mono n _ (by omega))) b
    have back : U ∩ P n ⊆ T := by
      intro x hx
      have ⟨xu,xp⟩ := mem_inter.mp hx
      by_contra z
      have k : r (insert x T) = r T := by
        have ht : r T ≤ r (insert x T) := by rcases hb T x with l|l <;> linarith
        have mono' (X Y : Finset α) (xy : X ⊆ Y) : r X ≤ r Y := by
          suffices ∀ Z, r X ≤ r (X ∪ Z) by simpa [union_eq_right.mpr xy] using this Y
          intro Z
          induction Z using Finset.induction_on with
          | empty => simp
          | @insert y Z _ ih =>
            rw [union_insert]
            rcases hb (X ∪ Z) y with l|l <;> linarith
        exact le_antisymm ((mono' _ _ (insert_subset xp t)).trans v.symm.le) ht
      have pool : T ⊆ U.erase x := subset_erase.mpr ⟨tu,z⟩
      have same := hc T _ pool x k
      rw [insert_erase xu] at same
      have upper (Z : Finset α) : r Z ≤ Z.card := by
        induction Z using Finset.induction_on with
        | empty => simp [h0]
        | @insert y Z hy ih =>
          rw [card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one]
          rcases hb Z y with l|l <;> linarith
      have less := upper (U.erase x)
      have smaller : ((U.erase x).card:ℝ) < U.card := by exact_mod_cast card_erase_lt_of_mem xu
      linarith
    refine ⟨U,u,a,w,?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with q|q
    · rw [q,inter_eq_left.mpr u,← a,w]
    have same : U ∩ P j = T ∩ P j := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨back (mem_inter.mpr ⟨h.1,mono j n (by omega) h.2⟩),h.2⟩,
        fun h => ⟨tu h.1,h.2⟩⟩
    rw [same,eq _ (by omega)]

private theorem pg_columns (m : ℕ) (r : Finset (ℕ × ℕ) → ℝ)
    (h0 : r ∅ = 0) (hb : ∀ S x, r (insert x S) = r S ∨ r (insert x S) = r S + 1)
    (hc : ∀ S T, S ⊆ T → ∀ x, r (insert x S) = r S → r (insert x T) = r T)
    (hh : ∀ S ⊆ (range m) ×ˢ (range m), (S.card:ℝ) ≤ 2*r S) :
    (m:ℝ) * m ≤ (∑ i ∈ range m, r (({i} : Finset ℕ) ×ˢ (range m))) +
      ∑ j ∈ range m, (2*r ((range m) ×ˢ (range j)) - (m:ℝ)*j) := by
  classical
  let A := range m
  let P (j) := A ×ˢ (range j)
  let R (i j) := ({i} : Finset ℕ) ×ˢ (range j)
  have step (j : ℕ) (hj : j < m) :
      (m:ℝ) ≤ (∑ i ∈ A, (r (R i (j+1)) - r (R i j))) + (2*r (P j) - (m:ℝ)*j) := by
    let L := A.filter fun i => r (insert (i,j) (R i j)) = r (R i j)
    let E := L ×ˢ {j}
    have add (i) : R i (j+1) = insert (i,j) (R i j) := by
      ext ⟨x,y⟩
      simp only [R,mem_product,mem_singleton,mem_range,mem_insert,Prod.mk.injEq]
      omega
    have span (z) (hz : z ∈ E) : r (insert z (P j)) = r (P j) := by
      obtain ⟨x,y⟩ := z
      obtain ⟨a,b⟩ := mem_product.mp hz
      obtain ⟨ax,l⟩ := mem_filter.mp a
      have jy : y = j := mem_singleton.mp b
      subst y
      apply hc (R x j) _ _ _ l
      exact product_subset_product (singleton_subset_iff.mpr ax) Subset.rfl
    have pe : P j ∪ E ⊆ A ×ˢ (range m) := by
      apply union_subset
      · exact product_subset_product Subset.rfl (range_mono hj.le)
      · exact product_subset_product (filter_subset _ _) (singleton_subset_iff.mpr (mem_range.mpr hj))
    have d : Disjoint (P j) E := by
      refine disjoint_left.mpr ?_
      intro z a b
      have x := mem_range.mp (mem_product.mp a).2
      have y := mem_singleton.mp (mem_product.mp b).2
      omega
    have bound := hh _ pe
    rw [pg_spanned r hc _ _ span,card_union_of_disjoint d] at bound
    simp only [P,E,card_product,card_singleton,mul_one,A,card_range,Nat.cast_add,
      Nat.cast_mul] at bound
    have count : (∑ i ∈ A, (r (R i (j+1)) - r (R i j))) + L.card = (m:ℝ) := by
      have c : (L.card:ℝ) = ∑ i ∈ A, if i ∈ L then (1:ℝ) else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _)]
        simp [L]
      rw [c,← sum_add_distrib]
      calc
        _ = ∑ _i ∈ A, (1:ℝ) := by
          refine sum_congr rfl ?_
          intro i hi
          rw [add]
          simp only [L,mem_filter,hi,true_and]
          rcases hb (R i j) (i,j) with h|h <;> simp [h]
        _ = _ := by simp [A]
    unfold P A at *
    linarith
  have all (k : ℕ) (hk : k ≤ m) :
      (k:ℝ)*m ≤ (∑ i ∈ A, r (R i k)) +
        ∑ j ∈ range k, (2*r (P j) - (m:ℝ)*j) := by
    induction k with
    | zero => simp [R,h0]
    | succ k ih =>
      have h := step k hk
      rw [sum_sub_distrib] at h
      rw [sum_range_succ,Nat.cast_succ]
      linarith [ih (by omega)]
  exact all m le_rfl

private theorem pg_sum (m : ℕ) (A : Finset ℕ) (S : Finset (ℕ × ℕ))
    (hs : S ⊆ A ×ˢ (range m)) :
    (∑ z ∈ S, (2*(m:ℝ) - 1 - z.2)) =
    (m:ℝ)*S.card + ∑ j ∈ range m, ((S ∩ A ×ˢ (range j)).card:ℝ) := by
  classical
  have inter (j) : ((S ∩ A ×ˢ (range j)).card:ℝ) =
      ∑ z ∈ S, if z.2 < j then (1:ℝ) else 0 := by
    have e : S ∩ A ×ˢ (range j) = S.filter fun z => z.2 < j := by
      ext z
      simp only [mem_inter,mem_product,mem_range,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_product.mp (hs h.1)).1,h.2⟩⟩
    rw [e,← sum_filter]
    simp
  simp_rw [inter]
  rw [sum_comm (s := range m),show (m:ℝ)*S.card = ∑ _z ∈ S, (m:ℝ) by simp [mul_comm],
    ← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have h := mem_range.mp (mem_product.mp (hs hz)).2
  have e : (range m).filter (fun j => z.2 < j) = Ico (z.2+1) m := by
    ext
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub h,Nat.cast_succ]
  ring

theorem prefix_two_sparse_matroid_grid (m : ℕ) (hm : 0 < m) (r : Finset (ℕ × ℕ) → ℝ)
    (h0 : r ∅ = 0) (hb : ∀ S x, r (insert x S) = r S ∨ r (insert x S) = r S + 1)
    (hc : ∀ S T, S ⊆ T → ∀ x, r (insert x S) = r S → r (insert x T) = r T)
    (hh : ∀ S ⊆ (Finset.range m) ×ˢ (Finset.range m), (S.card:ℝ) ≤ 2*r S) :
    ∃ (A : Finset ℕ) (T : Finset (ℕ × ℕ)),
      (A = Finset.range m ∨ ∃ i ∈ Finset.range m, A = {i}) ∧
      T ⊆ A ×ˢ (Finset.range m) ∧ r T = T.card ∧
      (m:ℝ)/12 ≤ ∑ z ∈ A ×ˢ (Finset.range m),
        (if z ∈ T then (1:ℝ) else -1) * ((2*(m:ℝ) - 1 - z.2) / (4*m)) := by
  classical
  let E (A : Finset ℕ) (j : ℕ) := 2 * r (A ×ˢ (range j)) - (A.card:ℝ) * j
  have pos (A) (a : A ⊆ range m) (j) (hj : j ≤ m) : 0 ≤ E A j := by
    have l := hh _ (product_subset_product a (range_mono hj))
    rw [card_product,card_range,Nat.cast_mul] at l
    exact sub_nonneg.mpr l
  have heavy : ∃ A : Finset ℕ, (A = range m ∨ ∃ i ∈ range m, A = {i}) ∧
      (m:ℝ)*m / 3 ≤ (m:ℝ)*E A m + ∑ j ∈ range m, E A j := by
    by_contra! low
    have full := low (range m) (Or.inl rfl)
    have each (i) (hi : i ∈ range m) :
        2*r (({i} : Finset ℕ) ×ˢ (range m)) < (m:ℝ) + m/3 := by
      have c := low {i} (.inr ⟨i,hi,rfl⟩)
      have z := sum_nonneg (s := range m)
        (fun j hj => pos {i} (singleton_subset_iff.mpr hi) j (mem_range.mp hj).le)
      have b : (m:ℝ) * E {i} m < (m:ℝ)*(m/3) := by linarith
      have b' := lt_of_mul_lt_mul_left b (by positivity)
      simp only [E,card_singleton,Nat.cast_one,one_mul] at b'
      linarith
    have h := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne') each
    rw [sum_const,nsmul_eq_mul,card_range,← mul_sum] at h
    have e := mul_nonneg (show (0:ℝ) ≤ m by positivity) (pos _ (Subset.refl (range m)) m le_rfl)
    have q := pg_columns m r h0 hb hc hh
    simp only [E,card_range] at full e
    linarith
  obtain ⟨A,ha,heavy⟩ := heavy
  let P := fun j => A ×ˢ (range j)
  obtain ⟨T,t,b,v,exactT⟩ := pg_greedy r h0 hb hc P
    (fun _ _ l => product_subset_product Subset.rfl (range_mono l)) m
  refine ⟨A,T,ha,t,b,?_⟩
  let w := fun z : ℕ × ℕ => 2*(m:ℝ) - 1 - z.2
  have eq : (∑ z ∈ P m, (if z ∈ T then (1:ℝ) else -1) * (w z / (4*m))) =
      (2 * ∑ z ∈ T, w z - ∑ z ∈ P m, w z) / (4*m) := by
    have y : (∑ z ∈ T, w z) = ∑ z ∈ P m, if z ∈ T then w z else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr t]
    rw [y,mul_sum,← sum_sub_distrib,sum_div]
    refine sum_congr rfl ?_
    intro z _
    split <;> ring
  change _ ≤ ∑ z ∈ P m, (if z ∈ T then (1:ℝ) else -1) * (w z / (4*m))
  rw [eq,le_div_iff₀ (by positivity : (0:ℝ) < 4*m)]
  have y := pg_sum m A T t
  have z := pg_sum m A (P m) (Subset.refl _)
  have zy : (∑ j ∈ range m, ((T ∩ A ×ˢ (range j)).card:ℝ)) =
      ∑ j ∈ range m, r (A ×ˢ (range j)) := by
    exact sum_congr rfl fun j hj => exactT j (mem_range.mp hj).le
  have zz : (∑ j ∈ range m, ((P m ∩ A ×ˢ (range j)).card:ℝ)) =
      ∑ j ∈ range m, (A.card:ℝ)*j := by
    refine sum_congr rfl ?_
    intro j hj
    have sm : A ×ˢ (range j) ⊆ P m :=
      product_subset_product Subset.rfl (range_mono (mem_range.mp hj).le)
    rw [inter_eq_right.mpr sm,card_product,card_range,Nat.cast_mul]
  rw [zy,← b,v] at y
  rw [zz] at z
  dsimp only [P] at v y z
  rw [card_product,card_range,Nat.cast_mul] at z
  dsimp only [E] at heavy
  rw [sum_sub_distrib,← mul_sum] at heavy
  unfold w P
  rw [y,z]
  linarith
