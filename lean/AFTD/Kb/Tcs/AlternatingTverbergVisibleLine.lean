import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_visible_line

Topic: combinatorics   Node: e0ca3bde08c9

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

For d−1 fixed rows, insert one of three increasing rows. With the orientations specified by ordered minors, the value at any query of the middle form is a strictly positive linear combination of the two outer values.
-/

set_option maxHeartbeats 3000000

/-- For d−1 fixed rows, insert one of three increasing rows. With the orientations specified by ordered minors, the value at any query of the middle form is a strictly positive linear combination of the two outer values. -/
theorem alternating_tverberg_visible_line {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (H : Finset (Fin m)) (hH : H.card+1 = d)
    (u : Fin 3 → Fin m) (hu : StrictMono u) (hoff : ∀ i, u i ∉ H)
    (G : Fin 3 → (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (gz : ∀ i k, k ∈ insert (u i) H → G i (Matrix.vecCons 1 (p k)) = 0)
    (gs : ∀ i k, k ∉ insert (u i) H →
      0 < (-1 : ℝ)^((insert (u i) H).filter (· < k)).card * G i (Matrix.vecCons 1 (p k)))
    (y : Fin (d+1) → ℝ) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ G 1 y = a * G 0 y + c * G 2 y := by
  classical
  let v (k) := Matrix.vecCons (1 : ℝ) (p k)
  let S (i) := insert (u i) H
  have sc (i) : (S i).card = d := by unfold S; rw [Finset.card_insert_of_notMem (hoff i),hH]
  let b := 0
  let F (i : Fin 3) := ((-1 : ℝ) ^ (b+i.val)) • G i
  have zero (i k) (hk : k ∈ S i) : F i (v k) = 0 := by
    simp only [F,LinearMap.smul_apply,smul_eq_mul,v,gz i k hk,mul_zero]
  have opp (i l j : Fin 3) (hi : i ≠ j) (hl : l ≠ j)
      (ord : (i < j ↔ l < j)) (adj : l.val=i.val+1) :
      0 < -(F l (v (u j))) / F i (v (u j)) := by
    have off (a) (ha : a ≠ j) : u j ∉ S a := by
      simpa [S,hoff j] using (hu.injective.ne ha.symm)
    have eq : ((S i).filter (· < u j)).card = ((S l).filter (· < u j)).card := by
      by_cases h : i < j
      · rw [show S i = insert (u i) H from rfl,show S l = insert (u l) H from rfl,
           Finset.filter_insert, Finset.filter_insert,if_pos (hu h),if_pos (hu (ord.mp h)),
           Finset.card_insert_of_notMem (by simp [hoff i]),
           Finset.card_insert_of_notMem (by simp [hoff l])]
      · simp [S,Finset.filter_insert,hu.lt_iff_lt,h,mt ord.mpr h]
    have a := gs i (u j) (off i hi)
    have c := gs l (u j) (off l hl)
    change 0 < (-1 : ℝ)^((S i).filter (· < u j)).card * G i (v (u j)) at a
    change 0 < (-1 : ℝ)^((S l).filter (· < u j)).card * G l (v (u j)) at c
    rw [← eq] at c
    have prod : 0 < G l (v (u j))*G i (v (u j)) := by
      have h := mul_pos c a
      rw [mul_mul_mul_comm,← sq,← pow_mul,Nat.mul_comm, pow_mul] at h
      norm_num at h
      exact h
    have h : 0 < -F l (v (u j)) * F i (v (u j)) := by
      simp only [F,LinearMap.smul_apply,smul_eq_mul,adj,← Nat.add_assoc,pow_succ,
        mul_neg_one,neg_mul,neg_neg]
      rw [mul_mul_mul_comm,← sq,← pow_mul,Nat.mul_comm, pow_mul]
      norm_num
      exact prod
    rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul h.ne')]
    exact div_pos h (mul_self_pos.mpr (right_ne_zero_of_mul h.ne'))
  have z0 : F 0 (v (u 0)) = 0 := zero 0 _ (Finset.mem_insert_self _ _)
  have z2 : F 2 (v (u 2)) = 0 := zero 2 _ (Finset.mem_insert_self _ _)
  let a := -F 1 (v (u 2)) / F 0 (v (u 2))
  let c := -F 2 (v (u 0)) / F 1 (v (u 0))
  have pa : 0 < a := opp 0 1 2 (by decide) (by decide) (by decide) rfl
  have pc : 0 < c := opp 1 2 0 (by decide) (by decide) (by decide) rfl
  let L := (c*a) • F 0 + c • F 1 + F 2
  have eval (x) : L x = c*a*F 0 x + c*F 1 x + F 2 x := rfl
  have lzero (k) (hk : k ∈ insert (u 2) (S 0)) : L (v k) = 0 := by
    rw [eval]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have nz : F 0 (v (u 2)) ≠ 0 := by
        intro h; simp [a,h] at pa
      have e : a * F 0 (v (u 2)) = -F 1 (v (u 2)) := div_mul_cancel₀ _ nz
      rw [mul_assoc c a,e,z2]; ring
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have nz : F 1 (v (u 0)) ≠ 0 := by
        intro h; simp [c,h] at pc
      have e : c * F 1 (v (u 0)) = -F 2 (v (u 0)) := div_mul_cancel₀ _ nz
      rw [e,z0]; ring
    · have h (i) := zero i k (Finset.mem_insert_of_mem hk)
      rw [h 0,h 1,h 2]; ring
  have two (i j : Fin 3) (h : j ≠ i) : (insert (u j) (S i)).card = d+1 := by
    rw [Finset.card_insert_of_notMem,sc]
    simpa [S,hoff j] using hu.injective.ne h
  have total : L y = 0 := by
    let f := (insert (u 2) (S 0)).orderEmbOfFin (two 0 2 (by decide))
    let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => v (f j) i
    have unit : IsUnit M.det := by
      apply isUnit_iff_ne_zero.mpr
      rcases hp with pos|neg
      · exact (pos f).ne'
      · exact (neg f).ne
    let z := Matrix.mulVec M⁻¹ y
    have h : M.mulVec z = y := by
      unfold z
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M unit,Matrix.one_mulVec]
    have hy' : ∑ j, z j • v (f j) = y := by
      funext i
      simpa only [Matrix.mulVec,dotProduct,M,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        mul_comm] using congrFun h i
    rw [← hy',map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,lzero _ ((insert (u 2) (S 0)).orderEmbOfFin_mem _ j),smul_zero]
  refine ⟨a,c⁻¹,pa,inv_pos.mpr pc,?_⟩
  rw [eval] at total
  simp only [F,LinearMap.smul_apply,smul_eq_mul,b,zero_add] at total
  norm_num at total
  apply mul_left_cancel₀ pc.ne'
  rw [mul_add,← mul_assoc c c⁻¹,mul_inv_cancel₀ pc.ne',one_mul]
  linarith
