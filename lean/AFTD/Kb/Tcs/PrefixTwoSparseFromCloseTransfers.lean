import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseFromOneSidedIntervals

/-!
# prefix_two_sparse_from_close_transfers

Topic: combinatorics   Node: cad319e27b8e

Provenance: original. Related work: OP-4561 and arXiv:2202.02217 section 4. Extends the one-sided scheduling reduction here by geometric splitting separately on the two sides of a bipartite graph.

Let q and G be real with 0 < q < 1 and G ≥ 0, and d,n natural numbers. Assume that for every label type with decidable equality, every two label sequences f and g of length n, and all real sequences a,b of length n taking values in [q/2,1/2], there are signs s(t) in {1,−1} for which the following holds on every half-open interval [l,r) with natural endpoints and every label i. Both the sum of s(t)a(t) over times in the interval with f(t)=i and the sum of −s(t)b(t) over times in the interval with g(t)=i are at most G. Then every sequence of n real vectors in dimension d with entries of absolute value at most 1 and at most two nonzero entries per vector admits signs in {1,−1} making every coordinate of every prefix sum at most 1+4G/(1−q) in absolute value.
-/

private theorem pb_close_classes {d n : ℕ} (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (v : Fin n → Fin d → ℝ) (hv : ∀ t i, 0 ≤ v t i ∧ v t i ≤ 1/2)
    (hs : ∀ t i j, 0 < v t i → 0 < v t j → i = j) :
    ∃ (f : Fin n → Option (Fin d × ℕ)) (a : Fin n → ℝ) (m : ℕ),
      (∀ t, q/2 ≤ a t ∧ a t ≤ 1/2) ∧
      ∀ t i, v t i = ∑ j ∈ Finset.range m,
        q^j * if f t = some (i,j) then a t else 0 := by
  classical
  have row (t : Fin n) : ∃ (r : Option (Fin d × ℕ)) (b : ℝ) (k : ℕ),
      (q/2 ≤ b ∧ b ≤ 1/2) ∧
      ∀ m > k, ∀ i, v t i = ∑ j ∈ Finset.range m,
        q^j * if r = some (i,j) then b else 0 := by
    by_cases h : ∃ i, 0 < v t i
    · obtain ⟨i,hi⟩ := h
      obtain ⟨k,h1,h2⟩ := exists_nat_pow_near_of_lt_one (x := 2*v t i)
        (by linarith) (by linarith [(hv t i).2]) hq hq'
      rw [pow_succ] at h1
      have hp : 0 < q^k := pow_pos hq _
      refine ⟨some (i,k),v t i/q^k,k,⟨(le_div_iff₀ hp).2 ?_,(div_le_iff₀ hp).2 ?_⟩,?_⟩
      · linarith
      · linarith
      intro m hm u
      by_cases e : i = u
      · subst u
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hm)]
        · rw [if_pos rfl, ← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ hp.ne']
        · intro j _ hne
          simp [Ne.symm hne]
      · have h0 : v t u = 0 :=
          le_antisymm (le_of_not_gt fun h' => e (hs _ _ _ hi h')) (hv _ _).1
        simp [e,h0]
    · refine ⟨none,1/2,0,⟨by linarith,le_rfl⟩,?_⟩
      intro m hm i
      have h0 : v t i = 0 :=
        le_antisymm (le_of_not_gt fun h' => h ⟨i,h'⟩) (hv _ _).1
      simp [h0]
  choose f a k ha h using row
  exact ⟨f,a,Finset.univ.sup k + 1,ha,
    fun t i => h t _ (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))) i⟩

private theorem pb_close_bound {n : ℕ} (q G : ℝ) (hq : 0 < q) (hq' : q < 1) (hg : 0 ≤ G)
    (I : Finset (Fin n)) (m : ℕ) (v : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (hv : ∀ t, v t = ∑ j ∈ Finset.range m, q^j * w j t)
    (hw : ∀ j, ∑ t ∈ I, w j t ≤ G) :
    ∑ t ∈ I, v t ≤ G / (1-q) := by
  have hgeo : ∑ j ∈ Finset.range m, q^j ≤ 1/(1-q) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-q),geom_sum_mul_of_le_one hq'.le]
    linarith [pow_nonneg hq.le m]
  simp_rw [hv]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range m, q^j * G := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hw j) (pow_nonneg hq.le j)
    _ = (∑ j ∈ Finset.range m, q^j) * G := (Finset.sum_mul _ _ _).symm
    _ ≤ 1/(1-q) * G := mul_le_mul_of_nonneg_right hgeo hg
    _ = _ := by ring

theorem prefix_two_sparse_from_close_transfers (q G : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hg : 0 ≤ G) (d n : ℕ)
    (h : ∀ (α : Type) [DecidableEq α] (f g : Fin n → α) (a b : Fin n → ℝ),
      (∀ t, (q/2 ≤ a t ∧ a t ≤ 1/2) ∧ (q/2 ≤ b t ∧ b t ≤ 1/2)) →
      ∃ s : Fin n → ℝ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ (l r : ℕ) (i : α),
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            if f t = i then s t * a t else 0) ≤ G ∧
          (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
            if g t = i then -(s t * b t) else 0) ≤ G)
    (v : Fin n → Fin d → ℝ) (hv : ∀ t i, |v t i| ≤ 1)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤
        1 + 4 * G / (1-q) := by
  classical
  rw [show 1+4*G/(1-q) = 1+2*(G/(1-q)+G/(1-q)) by ring]
  refine prefix_two_sparse_from_one_sided_intervals d n _ ?_ v hv hs
  intro u hu hu'
  let A := fun t i => max (u t i) 0
  let B := fun t i => max (-u t i) 0
  have ha (t i) : 0 ≤ A t i ∧ A t i ≤ 1/2 :=
    ⟨le_max_right _ _,max_le (abs_le.mp (hu t i)).2 (by norm_num)⟩
  have hb (t i) : 0 ≤ B t i ∧ B t i ≤ 1/2 :=
    ⟨le_max_right _ _,max_le (by linarith [(abs_le.mp (hu t i)).1]) (by norm_num)⟩
  have onea (t i j) (h1 : 0 < A t i) (h2 : 0 < A t j) : i = j := by
    simp [A] at h1 h2
    by_contra e
    exact (not_lt.mpr (hu' t i j e)) (mul_pos h1 h2)
  have oneb (t i j) (h1 : 0 < B t i) (h2 : 0 < B t j) : i = j := by
    simp [B] at h1 h2
    by_contra e
    exact (not_lt.mpr (hu' t i j e)) (mul_pos_of_neg_of_neg h1 h2)
  obtain ⟨f,a,m,hfa,hA⟩ := pb_close_classes q hq hq' A ha onea
  obtain ⟨g,b,p,hgb,hB⟩ := pb_close_classes q hq hq' B hb oneb
  obtain ⟨s,hsg,hsg'⟩ := h _ f g a b (fun t => ⟨hfa t,hgb t⟩)
  refine ⟨s,hsg,?_⟩
  intro l r i
  let I := Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have left : (∑ t ∈ I, s t * A t i) ≤ G/(1-q) := by
    refine pb_close_bound q G hq hq' hg I m _
      (fun j t => if f t = some (i,j) then s t*a t else 0) ?_
      (fun j => (hsg' l r (some (i,j))).1)
    intro t
    rw [hA,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  have right : (∑ t ∈ I, -(s t * B t i)) ≤ G/(1-q) := by
    refine pb_close_bound q G hq hq' hg I p _
      (fun j t => if g t = some (i,j) then -(s t*b t) else 0) ?_
      (fun j => (hsg' l r (some (i,j))).2)
    intro t
    rw [hB,Finset.mul_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> ring
  refine le_trans ?_ (add_le_add left right)
  rw [← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro t _
  have h0 : u t i = A t i - B t i := by
    dsimp [A,B]
    rcases le_total (u t i) 0 with hh|hh
    · rw [max_eq_right hh,max_eq_left (by linarith : 0 ≤ -u t i)]
      ring
    rw [max_eq_left hh,max_eq_right (by linarith : -u t i ≤ 0)]
    ring
  linear_combination s t * h0
