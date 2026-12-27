import AFTD.Prelude

/-!
# prefix_two_sparse_greedy_grid

Topic: combinatorics   Node: 08706c63b124

Provenance: original. Related work: OP-4561, IN-2865. Stronger local test motivated by prefix_two_sparse_matroid_grid and the topological transversal argument in section 3 of https://heguo.site/files/papers/intersectionsofmatroids.pdf. The half-cardinality condition here is necessary for the induced homological connectivity criterion. The earlier game obstruction in arXiv:2202.02217 section 5 applies to a different adaptive signing procedure.

Let m be a positive natural number and G a real number at least one half. Suppose a family K of finite sets of pairs of natural numbers contains the empty set and is closed under taking subsets. Within every subset S of the m by m grid with zero-based indices, each inclusion-maximal member of K contained in S has size at least half of the size of S. For each member of K lying in the grid give positive signs to its cells and negative signs to the others. Weight each cell in column k by (2m−1−k)/(4m). If for each such signing every prefix of every single row and the whole grid each have signed sum at most G, then m is at most 544 times G squared.
-/

open Finset

private theorem pf_growth {m : ℕ} (G w : ℝ) (hg : 0 < G) (hw : 1/4 ≤ w)
    (_hw' : w ≤ 1/2) (wg : w ≤ G) (x s : ℕ → ℝ)
    (hx : ∀ i ∈ range m, x i ≤ G)
    (hs : ∀ i ∈ range m, s i = 1 ∨ s i = -1)
    (pos : 0 ≤ ∑ i ∈ range m, x i) :
    (∑ i ∈ range m, (max 0 (x i + 2*G))^2) + (m : ℝ)/32 +
      2*w*(∑ i ∈ range m, s i * max 0 (x i + 2*G)) ≤
      ∑ i ∈ range m, (max 0 ((x i + s i * w) + 2*G))^2 := by
  have hd : 0 < 32 * G := by positivity
  have hpoint (i : ℕ) (hi : i ∈ range m) :
      (max 0 (x i + 2*G))^2 + (x i + G)/(32*G) +
        2*w*(s i * max 0 (x i + 2*G)) ≤
        (max 0 ((x i + s i * w) + 2*G))^2 := by
    by_cases h : -G ≤ x i
    · have hbefore : 0 ≤ x i + 2*G := by linarith only [hg, h]
      have hafter : 0 ≤ x i + s i * w + 2*G := by
        rcases hs i hi with hsi | hsi <;> rw [hsi] <;> linarith only [h, hw, wg]
      have hr : (x i + G)/(32*G) ≤ (1 : ℝ)/16 := by
        apply (div_le_iff₀ hd).mpr
        linarith only [hx i hi]
      have hsq : (1 : ℝ)/16 ≤ (s i * w)^2 := by
        rcases hs i hi with hsi | hsi <;> rw [hsi] <;>
          nlinarith only [hw, sq_nonneg (w - 1/4)]
      rw [max_eq_right hbefore, max_eq_right hafter]
      calc
        _ ≤ (x i + 2*G)^2 + (s i * w)^2 + 2*w*(s i * (x i + 2*G)) :=
          add_le_add (add_le_add le_rfl (hr.trans hsq)) le_rfl
        _ = _ := by ring
    · have hr : (x i + G)/(32*G) ≤ 0 := by
        apply (div_le_iff₀ hd).mpr
        linarith only [lt_of_not_ge h]
      by_cases ha : 0 ≤ x i + 2*G
      · rw [max_eq_right ha]
        have ht := mul_le_mul_of_nonneg_left
          (le_max_right (0 : ℝ) (x i + s i * w + 2*G)) ha
        nlinarith only [hr, ht,
          sq_nonneg (max 0 (x i + s i * w + 2*G) - (x i + 2*G))]
      · rw [max_eq_left (lt_of_not_ge ha).le]
        simpa using hr.trans (sq_nonneg (max 0 (x i + s i * w + 2*G)))
  have hbudget : (m : ℝ)/32 ≤ ∑ i ∈ range m, (x i + G)/(32*G) := by
    rw [← Finset.sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    apply (le_div_iff₀ hd).mpr
    rw [show (m : ℝ)/32 * (32*G) = (m : ℝ)*G by ring]
    exact le_add_of_nonneg_left pos
  have hsum := sum_le_sum (s := range m) hpoint
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hsum
  exact le_trans (add_le_add (add_le_add le_rfl hbudget) le_rfl) hsum


private theorem pf_account (m j : ℕ) (hm : 0 < m) (hj : j < m)
    (G : ℝ) (hg : 1/2 ≤ G) (E E' : ℝ) (he : 0 ≤ E) (_he' : 0 ≤ E')
    (x s : ℕ → ℝ)
    (hx : ∀ i ∈ range m, x i ≤ G)
    (hs : ∀ i ∈ range m, s i = 1 ∨ s i = -1)
    (hE : E' = E + ∑ i ∈ range m, s i)
    (ha : -(3*G*E) ≤ ∑ i ∈ range m, s i * max 0 (x i + 2*G)) :
    let w := (2*(m:ℝ)-1-j)/(4*m)
    let y := fun i => x i + s i * w
    let R := (∑ i ∈ range m, x i) - ((2*(m:ℝ)-j)/(4*m))*E
    let R' := (∑ i ∈ range m, y i) - ((2*(m:ℝ)-(j+1:ℕ))/(4*m))*E'
    0 ≤ R → 0 ≤ R' ∧
      (∑ i ∈ range m, (max 0 (x i + 2*G))^2) + 12*m*G*R + (m:ℝ)/32 ≤
      (∑ i ∈ range m, (max 0 (y i + 2*G))^2) + 12*m*G*R' := by
  intro w y R R' hR
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have jp : (0 : ℝ) ≤ j := by positivity
  have jm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj
  have dp : 0 < 4 * (m : ℝ) := by positivity
  have hw : 1/4 ≤ w := by
    unfold w
    apply (le_div_iff₀ dp).mpr
    linarith only [jm]
  have hw' : w ≤ 1/2 := by
    unfold w
    apply (div_le_iff₀ dp).mpr
    linarith only [jp]
  have pos : 0 ≤ ∑ i ∈ range m, x i := by
    have c : 0 ≤ (2*(m:ℝ)-j)/(4*m) := div_nonneg (by linarith only [mp, jm]) (by positivity)
    exact le_trans (mul_nonneg c he) (sub_nonneg.mp hR)
  have nextw : (2*(m:ℝ)-(j+1:ℕ))/(4*m) = w := by
    unfold w
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have gap : 4*(m:ℝ)*((2*(m:ℝ)-j)/(4*m) - w) = 1 := by
    unfold w
    rw [mul_sub, mul_div_cancel₀ _ dp.ne', mul_div_cancel₀ _ dp.ne']
    ring
  have step : 4*(m:ℝ)*(R' - R) = E := by
    dsimp only [R', R, y]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, nextw, hE]
    calc
      _ = 4*(m:ℝ)*((2*(m:ℝ)-j)/(4*m) - w)*E := by ring
      _ = E := by rw [gap, one_mul]
  constructor
  · have inc : 0 ≤ 4*(m:ℝ)*(R' - R) := by rw [step]; exact he
    exact hR.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right inc dp))
  have gp : 0 < G := by linarith only [hg]
  have grow := pf_growth (m := m) G w gp hw hw' (hw'.trans hg) x s hx hs pos
  have lower : -(3*G*E) ≤ 2*w*(∑ i ∈ range m, s i * max 0 (x i + 2*G)) := by
    calc
      _ ≤ 2*w*(-(3*G*E)) := by
        rw [mul_neg, neg_le_neg_iff]
        have h2 : 2*w ≤ 1 := by linarith only [hw']
        have hp : 0 ≤ 3*G*E := by positivity
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 hp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by linarith only [hw])
  have pay : 12*(m:ℝ)*G*R' - 12*(m:ℝ)*G*R = 3*G*E := by
    calc
      _ = 3*G*(4*(m:ℝ)*(R'-R)) := by ring
      _ = _ := by rw [step]
  unfold y
  linarith only [grow, lower, pay]


private theorem pf_greedy {α : Type} [DecidableEq α] (K : Finset α → Prop)
    (down : ∀ S T, S ⊆ T → K T → K S) (A D T : Finset α)
    (dis : Disjoint A D) (sub : T ⊆ A) (kt : K T)
    (mt : ∀ x ∈ A, x ∉ T → ¬K (insert x T))
    (half : ∀ S ⊆ A ∪ D, ∀ U ⊆ S, K U →
      (∀ x ∈ S, x ∉ U → ¬K (insert x U)) → (S.card : ℝ) ≤ 2 * U.card)
    (a : α → ℝ) (C : ℝ) (hc : 0 ≤ C) (ha : ∀ x ∈ D, 0 ≤ a x ∧ a x ≤ C) :
    ∃ U ⊆ A ∪ D, K U ∧ U ∩ A = T ∧
      (∀ x ∈ A ∪ D, x ∉ U → ¬K (insert x U)) ∧
      -(C * (2 * (T.card : ℝ) - A.card)) ≤
        ∑ x ∈ D, (if x ∈ U then (1 : ℝ) else -1) * a x := by
  classical
  revert dis sub kt mt half hc ha
  revert C
  revert T
  revert A
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro A T C dis sub kt mt half hc ha
    have he : 0 ≤ 2 * (T.card : ℝ) - A.card :=
      sub_nonneg.mpr (half A subset_union_left T sub kt mt)
    rcases D.eq_empty_or_nonempty with hD | hD
    · subst D
      simp only [union_empty, sum_empty]
      exact ⟨T, sub, kt, inter_eq_left.mpr sub, mt, neg_nonpos.mpr (mul_nonneg hc he)⟩
    obtain ⟨x, hx, hmax⟩ := D.exists_max_image a hD
    have xa : x ∉ A := Finset.disjoint_right.mp dis hx
    have xt : x ∉ T := fun h => xa (sub h)
    have hu : insert x A ∪ D.erase x = A ∪ D := by
      rw [insert_union_comm, insert_erase hx]
    have hd : Disjoint (insert x A) (D.erase x) := by
      refine Finset.disjoint_left.mpr ?_
      intro y hy hy'
      rcases mem_insert.mp hy with h | h
      · exact (mem_erase.mp hy').1 h
      · exact Finset.disjoint_left.mp dis h (mem_of_mem_erase hy')
    have ha' (y) (hy : y ∈ D.erase x) : 0 ≤ a y ∧ a y ≤ a x :=
      ⟨(ha y (mem_of_mem_erase hy)).1, hmax y (mem_of_mem_erase hy)⟩
    -- Extend the maximal face by x exactly when the enlarged set is a face.
    obtain ⟨J, js, kj, mj, ja, step⟩ :
        ∃ J ⊆ insert x A, K J ∧
          (∀ y ∈ insert x A, y ∉ J → ¬K (insert y J)) ∧ J ∩ A = T ∧
          2 * (J.card : ℝ) - (insert x A).card =
            2 * (T.card : ℝ) - A.card + (if x ∈ J then (1 : ℝ) else -1) := by
      by_cases hk : K (insert x T)
      · refine ⟨insert x T, insert_subset_insert x sub, hk, ?_, ?_, ?_⟩
        · intro y hy hy' hbad
          have ne : y ≠ x := fun h => hy' (mem_insert.mpr (Or.inl h))
          have ya : y ∈ A := (mem_insert.mp hy).resolve_left ne
          have yt : y ∉ T := fun h => hy' (mem_insert_of_mem h)
          exact mt y ya yt (down _ _ (insert_subset_insert y (subset_insert x T)) hbad)
        · rw [insert_inter_of_notMem xa, inter_eq_left.mpr sub]
        · rw [card_insert_of_notMem xt, card_insert_of_notMem xa, if_pos (mem_insert_self x T)]
          push_cast
          ring
      · refine ⟨T, sub.trans (subset_insert x A), kt, ?_, inter_eq_left.mpr sub, ?_⟩
        · intro y hy hy'
          rcases mem_insert.mp hy with h | h
          · subst y
            exact hk
          · exact mt y h hy'
        · rw [card_insert_of_notMem xa, if_neg xt]
          push_cast
          ring
    have tail := ih (D.erase x) (erase_ssubset hx) (insert x A) J (a x) hd js kj mj
    simp only [hu] at tail
    obtain ⟨U, us, ku, uj, mu, bound⟩ := tail half (ha x hx).1 ha'
    have ua : U ∩ A = T := by
      calc
        _ = (U ∩ insert x A) ∩ A := by
          rw [inter_assoc, inter_eq_right.mpr (subset_insert x A)]
        _ = T := by rw [uj, ja]
    refine ⟨U, us, ku, ua, mu, ?_⟩
    have hxU : x ∈ U ↔ x ∈ J := by
      rw [← uj, mem_inter]
      simp
    have hsign : (if x ∈ U then (1 : ℝ) else -1) = (if x ∈ J then (1 : ℝ) else -1) := by
      simp only [hxU]
    -- The change of signed cardinality cancels the contribution from x.
    rw [step] at bound
    rw [← add_sum_erase D _ hx, hsign]
    apply (neg_le_neg (mul_le_mul_of_nonneg_right (ha x hx).2 he)).trans
    calc
      _ = (if x ∈ J then (1 : ℝ) else -1) * a x +
          -(a x * (2 * (T.card : ℝ) - A.card + (if x ∈ J then (1 : ℝ) else -1))) := by
        ring
      _ ≤ _ := add_le_add le_rfl bound

theorem prefix_two_sparse_greedy_grid (m : ℕ) (hm : 0 < m) (G : ℝ) (hg : 1/2 ≤ G)
    (K : Finset (ℕ × ℕ) → Prop) (h0 : K ∅)
    (down : ∀ S T, S ⊆ T → K T → K S)
    (half : ∀ S ⊆ (Finset.range m) ×ˢ (Finset.range m), ∀ U ⊆ S, K U →
      (∀ x ∈ S, x ∉ U → ¬ K (insert x U)) → (S.card:ℝ) ≤ 2*U.card)
    (row : ∀ T ⊆ (Finset.range m) ×ˢ (Finset.range m), K T →
      ∀ i ∈ Finset.range m, ∀ j ≤ m, (∑ k ∈ Finset.range j,
        (if (i,k) ∈ T then (1:ℝ) else -1) * ((2*(m:ℝ)-1-k)/(4*m))) ≤ G)
    (all : ∀ T ⊆ (Finset.range m) ×ˢ (Finset.range m), K T →
      (∑ i ∈ Finset.range m, ∑ k ∈ Finset.range m,
        (if (i,k) ∈ T then (1:ℝ) else -1) * ((2*(m:ℝ)-1-k)/(4*m))) ≤ G) :
    (m:ℝ) ≤ 544*G^2 := by
  classical
  let P (j : ℕ) := range m ×ˢ range j
  let E (j : ℕ) (T : Finset (ℕ × ℕ)) := 2*(T.card:ℝ) - (P j).card
  let f (T : Finset (ℕ × ℕ)) (z : ℕ × ℕ) := if z ∈ T then (1:ℝ) else -1
  let w (k : ℕ) := (2*(m:ℝ)-1-k)/(4*m)
  let X (j : ℕ) (T : Finset (ℕ × ℕ)) (i : ℕ) := ∑ k ∈ range j, f T (i,k) * w k
  let R (j : ℕ) (T : Finset (ℕ × ℕ)) :=
    (∑ i ∈ range m, X j T i) - ((2*(m:ℝ)-j)/(4*m))*E j T
  let V (x : ℕ → ℝ) := ∑ i ∈ range m, (max 0 (x i + 2*G))^2
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have gp : 0 < G := by linarith
  have sub (j) (hj : j ≤ m) : P j ⊆ P m :=
    product_subset_product Subset.rfl (range_mono hj)
  have step (j : ℕ) (hj : j ≤ m) :
      ∃ T ⊆ P j, K T ∧ (∀ x ∈ P j, x ∉ T → ¬ K (insert x T)) ∧ 0 ≤ R j T ∧
        4*G^2*m + (j:ℝ)*m/32 ≤ V (X j T) + 12*m*G*R j T := by
    induction j with
    | zero =>
      refine ⟨∅,empty_subset _,h0,?_,?_,?_⟩
      · simp [P]
      · simp [R,E,X,P]
      · simp [V,X,R,E,P,max_eq_right (by positivity : (0:ℝ) ≤ 2*G)]
        linarith
    | succ j ih =>
      obtain ⟨T,t,kt,mt,prev,bound⟩ := ih (by omega)
      let D := range m ×ˢ ({j} : Finset ℕ)
      have eq : P j ∪ D = P (j+1) := by
        ext z
        simp only [P,D,mem_union,mem_product,mem_singleton,mem_range]
        omega
      have dis : Disjoint (P j) D := by
        refine disjoint_left.mpr ?_
        intro z a b
        have e := mem_singleton.mp (mem_product.mp b).2
        have o := mem_range.mp (mem_product.mp a).2
        omega
      have hh : P j ∪ D ⊆ P m := eq.le.trans (sub _ hj)
      have hx (i) (hi : i ∈ range m) : X j T i ≤ G :=
        row T (t.trans (sub _ (by omega))) kt i hi _ (by omega)
      let a (z : ℕ × ℕ) := max 0 (X j T z.1 + 2*G)
      have ha (z) (hz : z ∈ D) : 0 ≤ a z ∧ a z ≤ 3*G :=
        ⟨le_max_left _ _,max_le (by positivity) (by linarith [hx _ (mem_product.mp hz).1])⟩
      obtain ⟨U,u,ku,ut,mu,weight⟩ := pf_greedy K down (P j) D T dis t kt mt
        (fun S s => half S (s.trans hh)) a (3*G) (by positivity) ha
      rw [eq] at u mu
      let s (i : ℕ) := f U (i,j)
      have hs (i) (_ : i ∈ range m) : s i = 1 ∨ s i = -1 := by
        unfold s f
        split <;> simp
      have e0 : 0 ≤ E j T :=
        sub_nonneg.mpr (half _ (sub _ (by omega)) _ t kt mt)
      have e1 : 0 ≤ E (j+1) U := sub_nonneg.mpr (half _ (sub _ hj) _ u ku mu)
      have eg (l : ℕ) (B : Finset (ℕ × ℕ)) (bs : B ⊆ P l) :
          E l B = ∑ z ∈ P l, f B z := by
        have r : (B.card:ℝ) = ∑ z ∈ P l, if z ∈ B then (1:ℝ) else 0 := by
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr bs]
          simp
        have r' : ((P l).card:ℝ) = ∑ _z ∈ P l, (1:ℝ) := by simp
        unfold E
        rw [r,r',mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun z _ => ?_
        unfold f
        split <;> norm_num
      have stay (z) (hz : z ∈ P j) : f U z = f T z := by simp [f,← ut,hz]
      have delta : E (j+1) U = E j T + ∑ i ∈ range m, s i := by
        rw [eg _ _ u,eg _ _ t,← eq,sum_union dis]
        have keep : (∑ z ∈ P j, f U z) = ∑ z ∈ P j, f T z := sum_congr rfl stay
        rw [keep]
        simp only [D,sum_product,sum_singleton,s]
      rw [show D = range m ×ˢ ({j} : Finset ℕ) from rfl,sum_product] at weight
      simp only [sum_singleton] at weight
      let y := fun i => X j T i + s i * w j
      have yeq (i) (hi : i ∈ range m) : y i = X (j+1) U i := by
        dsimp only [y,X,s]
        rw [sum_range_succ]
        congr 1
        exact sum_congr rfl (fun k hk => by rw [stay (i,k) (mem_product.mpr ⟨hi,hk⟩)])
      have ry : (∑ i ∈ range m, y i) = ∑ i ∈ range m, X (j+1) U i := sum_congr rfl yeq
      have vy : V y = V (X (j+1) U) := by
        exact sum_congr rfl fun i hi => by rw [yeq i hi]
      have acc := pf_account m j hm hj G hg (E j T) (E (j+1) U) e0 e1 (X j T) s hx hs delta weight
      obtain ⟨rr,bb⟩ := acc prev
      change 0 ≤ (∑ i ∈ range m, y i) - _ at rr
      change V (X j T) + 12*m*G*R j T + (m:ℝ)/32 ≤
        V y + 12*m*G*((∑ i ∈ range m, y i) - ((2*(m:ℝ)-(j+1:ℕ))/(4*m))*E (j+1) U) at bb
      rw [ry] at rr
      rw [ry,vy] at bb
      refine ⟨U,u,ku,mu,rr,?_⟩
      change _ ≤ V (X (j+1) U) + 12*m*G*R (j+1) U at bb
      rw [Nat.cast_succ]
      linarith only [bound,bb]
  obtain ⟨T,t,kt,mt,_,bound⟩ := step m le_rfl
  have vr : V (X m T) ≤ (m:ℝ)*(3*G)^2 := by
    have h (i) (hi : i ∈ range m) : (max 0 (X m T i + 2*G))^2 ≤ (3*G)^2 := by
      have c : X m T i ≤ G := row T t kt i hi m le_rfl
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) (by linarith)) 2
    simpa [V] using sum_le_sum h
  have rg : R m T ≤ G := by
    have p : 0 ≤ E m T := sub_nonneg.mpr (half _ (Subset.refl _) _ t kt mt)
    exact (sub_le_self _ (mul_nonneg (div_nonneg (by linarith) (by positivity)) p)).trans (all T t kt)
  have mrg := mul_le_mul_of_nonneg_left rg (by positivity : (0:ℝ) ≤ 12*m*G)
  apply le_of_mul_le_mul_left _ mp
  linarith only [bound,vr,mrg]
