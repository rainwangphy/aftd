import AFTD.Prelude
import AFTD.Kb.Tcs.IsCanopy
import AFTD.Kb.Tcs.IsIntersectionPattern
import AFTD.Kb.Tcs.DyadicSumInj
import AFTD.Kb.Tcs.DyadicSumLtOne

/-!
# canopy_is_intersection_pattern

Topic: combinatorics   Node: f9489a0d5c0b

Provenance: formalization of a published result. Source: arXiv:2612.40891, Lemma 11

For every natural number n ≥ 1 and every finite set of binary vectors A : Finset (Fin n → Fin 2), if A is a canopy (is_canopy A) and A is non-empty (A.Nonempty), then A is an intersection pattern (is_intersection_pattern A).
-/

/-- Every non-empty canopy A ⊆ {0, 1}^n is an intersection pattern in ℝ^n. -/
theorem canopy_is_intersection_pattern {n : ℕ} (hn : 1 ≤ n)
    (A : Finset (Fin n → Fin 2)) (hA_canopy : is_canopy A) (hA_nonempty : A.Nonempty) :
    is_intersection_pattern A := by
  classical
  let d : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  let pv : (Fin n → Fin 2) → Fin n := fun v =>
    if hv : v ∈ A then Classical.choose (hA_canopy v hv) else d
  have pv_spec : ∀ v, v ∈ A → v (pv v) = 1 ∧ ∀ u ∈ A, u ≠ v → u (pv v) = 0 := by
    intro v hv
    dsimp [pv]
    rw [dif_pos hv]
    exact Classical.choose_spec (hA_canopy v hv)
  let P : Finset (Fin n) := A.image pv
  have pv_inj_on : ∀ v ∈ A, ∀ u ∈ A, pv v = pv u → v = u := by
    intro v hv u hu h
    by_contra hne
    have hvspec := pv_spec v hv
    have huspec := pv_spec u hu
    have hzero : u (pv v) = 0 := hvspec.2 u hu (Ne.symm hne)
    rw [h] at hzero
    rw [huspec.1] at hzero
    norm_num at hzero
  have binary_val : ∀ (f : Fin n → Fin 2) (j : Fin n), f j = 0 ∨ f j = 1 := by
    intro f j
    have hval : (f j).val = 0 ∨ (f j).val = 1 := by
      have := (f j).isLt
      omega
    rcases hval with h0 | h1
    · left
      apply Fin.ext
      simpa using h0
    · right
      apply Fin.ext
      simpa using h1
  let w : Fin n → ℝ := fun j => (1 / 2 : ℝ) ^ (j.val + 1)
  let tail : (Fin n → Fin 2) → ℝ := fun f =>
    ∑ j : Fin n, if j ∈ P then 0 else (1 / 4 : ℝ) * w j * (f j : ℝ)
  let vOf : Fin n → (Fin n → Fin 2) := fun j =>
    if hj : j ∈ P then Classical.choose (Finset.mem_image.mp hj) else fun _ => 0
  have vOf_mem : ∀ j, j ∈ P → vOf j ∈ A := by
    intro j hj
    dsimp [vOf]
    rw [dif_pos hj]
    exact (Classical.choose_spec (Finset.mem_image.mp hj)).1
  have vOf_pv : ∀ j, j ∈ P → pv (vOf j) = j := by
    intro j hj
    dsimp [vOf]
    rw [dif_pos hj]
    exact (Classical.choose_spec (Finset.mem_image.mp hj)).2
  have vOf_pv_self : ∀ v, v ∈ A → vOf (pv v) = v := by
    intro v hv
    have hj : pv v ∈ P := by
      dsimp [P]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    exact pv_inj_on (vOf (pv v)) (vOf_mem (pv v) hj) v hv (vOf_pv (pv v) hj)
  let a : Fin n → ℝ := fun j =>
    if j ∈ P then 1 - tail (vOf j) else (1 / 4 : ℝ) * w j
  have tail_nonneg : ∀ f : Fin n → Fin 2, 0 ≤ tail f := by
    intro f
    apply Finset.sum_nonneg
    intro j hj
    by_cases hjp : j ∈ P
    · simp [hjp]
    · simp only [hjp, if_false]
      have hwj : 0 ≤ w j := by
        dsimp [w]
        positivity
      have hfj : 0 ≤ (f j : ℝ) := by
        rcases binary_val f j with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      positivity
  have tail_lt_quarter : ∀ f : Fin n → Fin 2, tail f < (1 / 4 : ℝ) := by
    intro f
    have hle : tail f ≤ ∑ j : Fin n, (1 / 4 : ℝ) * w j * (f j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hjp : j ∈ P
      · simp [hjp]
        have hwj : 0 ≤ w j := by dsimp [w]; positivity
        have hfj : 0 ≤ (f j : ℝ) := by
          rcases binary_val f j with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        positivity
      · simp [hjp]
    have heq : (∑ j : Fin n, (1 / 4 : ℝ) * w j * (f j : ℝ)) =
        (1 / 4 : ℝ) * (∑ j : Fin n, w j * (f j : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hdy := dyadic_sum_lt_one f
    rw [heq] at hle
    nlinarith
  have a_private : ∀ v, v ∈ A → a (pv v) = 1 - tail v := by
    intro v hv
    have hj : pv v ∈ P := by
      dsimp [P]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    dsimp [a]
    rw [if_pos hj, vOf_pv_self v hv]
  have a_private_gt : ∀ j, j ∈ P → (3 / 4 : ℝ) < a j := by
    intro j hj
    dsimp [a]
    rw [if_pos hj]
    have := tail_lt_quarter (vOf j)
    linarith
  have a_private_nonneg : ∀ j, j ∈ P → 0 ≤ a j := by
    intro j hj
    linarith [a_private_gt j hj]
  have a_nonprivate : ∀ j, j ∉ P → a j = (1 / 4 : ℝ) * w j := by
    intro j hj
    dsimp [a]
    rw [if_neg hj]
  have a_nonprivate_nonneg : ∀ j, j ∉ P → 0 ≤ a j := by
    intro j hj
    rw [a_nonprivate j hj]
    have hwj : 0 ≤ w j := by dsimp [w]; positivity
    positivity
  have sum_split : ∀ x : Fin n → Fin 2,
      (∑ j : Fin n, a j * (x j : ℝ)) =
        (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) + tail x := by
    intro x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjp : j ∈ P
    · simp [hjp]
    · simp [hjp, a_nonprivate j hjp]
  rw [is_intersection_pattern]
  refine ⟨hA_nonempty, a, 1, ?_, ?_⟩
  · intro ha0
    rcases hA_nonempty with ⟨v, hv⟩
    have hj : pv v ∈ P := by
      dsimp [P]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hpos := a_private_gt (pv v) hj
    have hzero : a (pv v) = 0 := by
      have := congrFun ha0 (pv v)
      simpa using this
    linarith
  · intro x
    constructor
    · intro hxsum
      have hxsum' : (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) + tail x = 1 := by
        rw [← sum_split x]
        exact hxsum
      let S : Finset (Fin n) := P.filter (fun j => x j = 1)
      have hprivate_eq : (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) = ∑ j ∈ S, a j := by
        have hS_indicator : (∑ j ∈ S, a j) = ∑ j : Fin n, if j ∈ S then a j else 0 := by
          simpa using (Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
            (p := fun j => j ∈ S) (f := fun j => a j)).symm
        rw [hS_indicator]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hjp : j ∈ P
        · by_cases hxj : x j = 1
          · have hxjr : (x j : ℝ) = 1 := by rw [hxj]; norm_num
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hjp, hxj⟩
            simp [hjp, hjS, hxjr]
          · have hxj0 : x j = 0 := by
              rcases binary_val x j with h0 | h1
              · exact h0
              · exact absurd h1 hxj
            have hxjr : (x j : ℝ) = 0 := by rw [hxj0]; norm_num
            have hjS : j ∉ S := by
              intro hmem
              exact hxj (Finset.mem_filter.mp hmem).2
            simp [hjp, hjS, hxjr]
        · have hjS : j ∉ S := by
            intro hmem
            exact hjp (Finset.mem_filter.mp hmem).1
          simp [hjp, hjS]
      have hS_nonempty : S.Nonempty := by
        by_contra hne
        have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hpriv0 : (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) = 0 := by
          rw [hprivate_eq, hSempty]
          simp
        have htail_eq : tail x = 1 := by linarith
        have := tail_lt_quarter x
        linarith
      have hS_unique : ∀ j ∈ S, ∀ k ∈ S, j = k := by
        intro j hjS k hkS
        by_contra hjk
        have hjP : j ∈ P := (Finset.mem_filter.mp hjS).1
        have hkP : k ∈ P := (Finset.mem_filter.mp hkS).1
        have hsubset : ({j, k} : Finset (Fin n)) ⊆ S := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact hjS
          · exact hkS
        have hle : (∑ i ∈ ({j, k} : Finset (Fin n)), a i) ≤ ∑ i ∈ S, a i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro i hiS hiNot
          exact a_private_nonneg i (Finset.mem_filter.mp hiS).1
        have hpair : (∑ i ∈ ({j, k} : Finset (Fin n)), a i) = a j + a k := by
          simp [hjk]
        have hgtj := a_private_gt j hjP
        have hgtk := a_private_gt k hkP
        have htailx := tail_nonneg x
        linarith
      rcases hS_nonempty with ⟨j0, hj0S⟩
      have hj0P : j0 ∈ P := (Finset.mem_filter.mp hj0S).1
      have hxj0 : x j0 = 1 := (Finset.mem_filter.mp hj0S).2
      have h_unique_eq : ∀ j ∈ S, j = j0 := fun j hj => hS_unique j hj j0 hj0S
      have hx_other_zero : ∀ j ∈ P, j ≠ j0 → x j = 0 := by
        intro j hjP hne
        have hnotS : j ∉ S := by
          intro hjS
          exact hne (h_unique_eq j hjS)
        rcases binary_val x j with h0 | h1
        · exact h0
        · exfalso
          exact hnotS (Finset.mem_filter.mpr ⟨hjP, h1⟩)
      let v : Fin n → Fin 2 := vOf j0
      have hvA : v ∈ A := vOf_mem j0 hj0P
      have hpvv : pv v = j0 := vOf_pv j0 hj0P
      have hvj0 : v j0 = 1 := by
        rw [← hpvv]
        exact (pv_spec v hvA).1
      have hv_other_zero : ∀ j ∈ P, j ≠ j0 → v j = 0 := by
        intro j hjP hne
        rcases Finset.mem_image.mp hjP with ⟨u, huA, huj⟩
        have huv : u ≠ v := by
          intro huv
          apply hne
          rw [← huj, huv, hpvv]
        have h := (pv_spec u huA).2 v hvA (Ne.symm huv)
        rwa [huj] at h
      have hsumS : (∑ j ∈ S, a j) = a j0 := by
        apply Finset.sum_eq_single j0
        · intro b hb hne
          exfalso
          exact hne (h_unique_eq b hb)
        · intro hnot
          exact absurd hj0S hnot
      have hprivate_j0 : (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) = a j0 := by
        rw [hprivate_eq, hsumS]
      have haj0 : a j0 = 1 - tail v := by
        rw [← hpvv]
        exact a_private v hvA
      have htail_eq : tail x = tail v := by
        rw [hprivate_j0, haj0] at hxsum'
        linarith
      let y : Fin n → Fin 2 := fun k => if k ∈ P then 0 else x k
      let z : Fin n → Fin 2 := fun k => if k ∈ P then 0 else v k
      have htail_y : tail y = tail x := by
        dsimp [tail, y]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hkp : k ∈ P <;> simp [hkp]
      have htail_z : tail z = tail v := by
        dsimp [tail, z]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hkp : k ∈ P <;> simp [hkp]
      have htailY : tail y = (1 / 4 : ℝ) * (∑ k : Fin n, w k * (y k : ℝ)) := by
        dsimp [tail]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hkp : k ∈ P
        · simp [y, hkp]
        · simp [y, hkp]
          ring
      have htailZ : tail z = (1 / 4 : ℝ) * (∑ k : Fin n, w k * (z k : ℝ)) := by
        dsimp [tail]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hkp : k ∈ P
        · simp [z, hkp]
        · simp [z, hkp]
          ring
      have hmul : (1 / 4 : ℝ) * (∑ k : Fin n, w k * (y k : ℝ)) =
          (1 / 4 : ℝ) * (∑ k : Fin n, w k * (z k : ℝ)) := by
        linarith
      have hdy_eq : (∑ k : Fin n, w k * (y k : ℝ)) =
          ∑ k : Fin n, w k * (z k : ℝ) := by
        nlinarith
      have hyz : y = z := dyadic_sum_inj y z hdy_eq
      have hxv : x = v := by
        funext k
        by_cases hkp : k ∈ P
        · by_cases hkj : k = j0
          · subst k
            rw [hxj0, hvj0]
          · rw [hx_other_zero k hkp hkj, hv_other_zero k hkp hkj]
        · have hk := congrFun hyz k
          simpa [y, z, hkp] using hk
      rw [hxv]
      exact hvA
    · intro hxA
      let j0 : Fin n := pv x
      have hj0P : j0 ∈ P := by
        dsimp [P]
        exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
      have hother : ∀ j ∈ P, j ≠ j0 → x j = 0 := by
        intro j hjP hne
        rcases Finset.mem_image.mp hjP with ⟨u, huA, huj⟩
        have hux : u ≠ x := by
          intro hux
          apply hne
          rw [← huj, hux]
        have h := (pv_spec u huA).2 x hxA (Ne.symm hux)
        rwa [huj] at h
      have hswitch : (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) =
          ∑ j ∈ P, a j * (x j : ℝ) := by
        simpa using (Finset.sum_ite_mem (Finset.univ : Finset (Fin n)) P
          (fun j => a j * (x j : ℝ)))
      have hprivP' : (∑ j ∈ P, a j * (x j : ℝ)) = a j0 * (x j0 : ℝ) := by
        apply Finset.sum_eq_single j0
        · intro j hjP hne
          have hxj := hother j hjP hne
          simp [hxj]
        · intro hnot
          exact absurd hj0P hnot
      have hprivP : (∑ j ∈ P, a j * (x j : ℝ)) = a j0 := by
        have hxj0 : (x j0 : ℝ) = 1 := by
          rw [(pv_spec x hxA).1]
          norm_num
        rw [hprivP', hxj0, mul_one]
      have hpriv : (∑ j : Fin n, if j ∈ P then a j * (x j : ℝ) else 0) = a j0 := by
        rw [hswitch, hprivP]
      have hsp := sum_split x
      rw [hpriv] at hsp
      have ha := a_private x hxA
      change a j0 = 1 - tail x at ha
      rw [ha] at hsp
      linarith
