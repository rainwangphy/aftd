import AFTD.Prelude

/-!
# prefix_two_sparse_balanced_repetition

Topic: combinatorics   Node: 7b407cde8ebd

Provenance: helper lemma. OP-4561, one-sided scheduling interval parameter from arXiv:2202.02217 section 4. The conversion for repeated balanced words and the total initial load criterion on stars are derived here. The gap insertion uses the nesting idea of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf Lemma 1.

Given natural d,n, real G ≥ 0 and a matrix v indexed by pairs of natural numbers whose row sums over i < d at each time t < n vanish, suppose each repetition count m permits signs for times t < mn with every coordinate i < d summing to at most G on every nonempty interval for the repeated data v(t modulo n,i). Then there are signs for one copy and real loads in [0,G] on all d rows at times 0 through n whose successive differences are the corresponding signed entries.
-/

private theorem pb_min_time (x : ℕ → ℕ → ℝ) :
    ∃ μ : ℕ → ℕ → ℕ, ∀ i t, μ i t ≤ t ∧ ∀ a ≤ t, x i (μ i t) ≤ x i a := by
  have h (i t : ℕ) : ∃ p ≤ t, ∀ a ≤ t, x i p ≤ x i a := by
    obtain ⟨p,hp,he⟩ := Finset.exists_min_image (Finset.range (t+1)) (x i)
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    exact ⟨p,Nat.le_of_lt_succ (Finset.mem_range.mp hp),
      fun a ha => he a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))⟩
  choose μ hμ using h
  exact ⟨μ,hμ⟩

theorem prefix_two_sparse_balanced_repetition (d n : ℕ) (v : ℕ → ℕ → ℝ)
    (G : ℝ) (hG : 0 ≤ G)
    (hz : ∀ t < n, ∑ i ∈ Finset.range d, v t i = 0)
    (h : ∀ m : ℕ, ∃ s : ℕ → ℝ, (∀ t < m*n, s t = 1 ∨ s t = -1) ∧
      ∀ i < d, ∀ p q : ℕ, p < q → q ≤ m*n →
        (∑ t ∈ Finset.Ico p q, s t * v (t % n) i) ≤ G) :
    ∃ s : ℕ → ℝ, (∀ t < n, s t = 1 ∨ s t = -1) ∧
      ∃ x : ℕ → ℕ → ℝ, (∀ i < d, ∀ t ≤ n, 0 ≤ x i t ∧ x i t ≤ G) ∧
        ∀ i < d, ∀ t < n, x i (t+1) - x i t = s t * v t i := by
  classical
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ => 1,fun _ _ => Or.inl rfl,fun _ _ => 0,fun _ _ _ _ => ⟨le_rfl,hG⟩,
      fun _ _ _ ht => (Nat.not_lt_zero _ ht).elim⟩
  have hn' := Nat.pos_of_ne_zero hn
  let sig := fun (b : Fin n → Bool) (t : ℕ) =>
    if h : t < n then (if b ⟨t,h⟩ then (1:ℝ) else -1) else 1
  let X := fun (b : Fin n → Bool) (i p : ℕ) =>
    ∑ t ∈ Finset.range p, sig b t * v t i
  by_contra no
  have bad (b : Fin n → Bool) : ∃ i < d, ∃ p ≤ n, ∃ q ≤ n, G < X b i q - X b i p := by
    by_contra! good
    obtain ⟨μ,hμ⟩ := pb_min_time (X b)
    refine no ⟨sig b,?_,fun i t => X b i t - X b i (μ i n),?_,?_⟩
    · intro t ht
      simp only [sig,dif_pos ht]
      split <;> simp
    · intro i hi t ht
      exact ⟨sub_nonneg.mpr ((hμ i n).2 t ht),good i hi _ (hμ i n).1 t ht⟩
    · intro i hi t ht
      dsimp [X]
      rw [Finset.sum_range_succ]
      ring
  choose i hi p hp q hq gap using bad
  let R := fun b => X b (i b) (q b) - X b (i b) (p b) - G
  obtain ⟨b0,_,hmin⟩ := Finset.exists_min_image Finset.univ R Finset.univ_nonempty
  have hpos : 0 < R b0 := sub_pos.mpr (gap b0)
  obtain ⟨m,hm⟩ := exists_nat_gt (d * G / R b0)
  obtain ⟨s,hs,hg⟩ := h m
  let Y := fun (j a : ℕ) => ∑ t ∈ Finset.range a, s t * v (t%n) j
  obtain ⟨μ,hμ⟩ := pb_min_time Y
  have hbal (a : ℕ) : ∑ j ∈ Finset.range d, Y j a = 0 := by
    dsimp [Y]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    rw [← Finset.mul_sum,hz _ (Nat.mod_lt t hn'),mul_zero]
  have hlim (j : ℕ) (hj : j < d) (a u : ℕ) (hau : a ≤ u) (hu : u ≤ m*n) :
      Y j u - Y j a ≤ G := by
    rcases hau.eq_or_lt with e|lt
    · rw [e,sub_self]; exact hG
    dsimp [Y]
    rw [← Finset.sum_Ico_eq_sub _ hau]
    exact hg j hj a u lt hu
  let F := fun a => ∑ j ∈ Finset.range d, Y j (μ j a)
  have hlower : 0 ≤ F (m*n) + d*G := by
    have hsum : ∑ j ∈ Finset.range d, Y j (m*n) ≤
        ∑ j ∈ Finset.range d, (Y j (μ j (m*n)) + G) := by
      apply Finset.sum_le_sum
      intro j hj
      linarith [hlim j (Finset.mem_range.mp hj) _ _ (hμ j (m*n)).1 le_rfl]
    rw [hbal,Finset.sum_add_distrib] at hsum
    simpa [F] using hsum
  have hdrop (r : ℕ) (hr : r < m) : F ((r+1)*n) + R b0 ≤ F (r*n) := by
    have hrn := Nat.mul_le_mul_right n hr
    rw [Nat.succ_mul] at hrn ⊢
    let b := fun t : Fin n => decide (s (r*n+t.val) = 1)
    have he (u : ℕ) (hu : u ≤ n) (j : ℕ) :
        Y j (r*n+u) = Y j (r*n) + X b j u := by
      induction u with
      | zero => simp [X]
      | succ t ih =>
        rw [← Nat.add_assoc]
        have hh : Y j (r*n+t+1) = Y j (r*n+t) + s (r*n+t) * v ((r*n+t)%n) j :=
          Finset.sum_range_succ _ _
        have hv : X b j (t+1) = X b j t + sig b t * v t j := Finset.sum_range_succ _ _
        have ht : t < n := hu
        have heq : sig b t = s (r*n+t) := by
          rcases hs (r*n+t) (by omega) with e|e <;> norm_num [sig,b,ht,e]
        rw [hh,hv,heq,ih (by omega),Nat.add_comm (r*n) t,Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt ht,add_assoc]
    have hgap : Y (i b) (μ (i b) (r*n+n)) + R b0 ≤ Y (i b) (μ (i b) (r*n)) := by
      have hu := (hμ (i b) (r*n+n)).2 (r*n+p b) (by have := hp b; omega)
      have hv := hlim (i b) (hi b) (μ (i b) (r*n)) (r*n+q b)
        (by have := (hμ (i b) (r*n)).1; omega) (by have := hq b; omega)
      rw [he _ (hp b)] at hu
      rw [he _ (hq b)] at hv
      have hm' := hmin b (Finset.mem_univ b)
      dsimp [R] at hm' ⊢
      linarith
    have hsum : (∑ j ∈ Finset.range d,
        (Y j (μ j (r*n+n)) + if i b = j then R b0 else 0)) ≤ F (r*n) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases e : i b = j
      · subst j
        simpa using hgap
      rw [if_neg e,add_zero]
      exact (hμ j (r*n+n)).2 _ ((hμ j (r*n)).1.trans (Nat.le_add_right _ _))
    rw [Finset.sum_add_distrib] at hsum
    simpa [F,hi b] using hsum
  have hup (r : ℕ) (hr : r ≤ m) : F (r*n) + (r:ℝ)*R b0 ≤ 0 := by
    induction r with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      unfold F
      apply Finset.sum_nonpos
      intro j _
      have hh := (hμ j 0).2 0 le_rfl
      simpa [Y] using hh
    | succ r ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),hdrop r hr]
  linarith [hup m le_rfl,(div_lt_iff₀ hpos).mp hm]
