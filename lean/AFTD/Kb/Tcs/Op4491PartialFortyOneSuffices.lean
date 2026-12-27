import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingSixHullsIntersect
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.OrderTypeHomogeneous6
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op_4491_partial_forty_one_suffices

Topic: combinatorics   Node: 7a2369f196be

Provenance: formalization of a published result. Source: arXiv:2612.40327 Section 5 -- Alternating Tverberg partitions with tolerance

The alternating partition into 6 sets of every order-type homogeneous set of 41 points in $\mathbb{R}^5$ having intersecting convex hulls is equivalent to 41 being the minimum number of points guaranteeing intersecting alternating convex hulls.
-/

set_option maxHeartbeats 12000000 in
def op_4491_partial_forty_one_suffices_C : Fin 6 → Fin 6 → ℤ :=
  ![ ![1004825142187200000000000, -3200000000, 8000000, 0, 0, 0],
     ![81494393239237760000000000, -92840627663780800000000, 32775188279888000000, -4141424256640000, 165161963600, -1876904],
     ![104491353082307200000000000, -363302196800803200000000, 295065317164144000000, -76005901923040000, 5284409017200, -76360982],
     ![138067708373262080000000000, -903325310703755200000000, 1198693901736360000000, -374328428804240000, 27520073062200, -403484636],
     ![-5058279836994240000000000, 20384004102795200000000, -13673934524344000000, 2215956781960000, -93036110000, 1021165],
     ![-320000000000000000000000000, 1339084131065547200000000, -1512860472656056000000, 452259798201960000, -32876607933000, 480701357] ]

def op_4491_partial_forty_one_suffices_u : Fin 40 → ℤ :=
  ![197,199,201,203,396,398,400,402,404,797,799,801,803,
    1597,1599,1601,1603,3196,3198,3200,3202,3204,6397,6399,
    6401,6403,12796,12798,12800,12802,12804,25597,25599,
    25601,25603,51196,51198,51200,51202,51204]

lemma op_4491_partial_forty_one_suffices_colsum :
    ∀ k : Fin 6, ∑ i : Fin 6, (op_4491_partial_forty_one_suffices_C i k : ℝ) = 0 := by
  intro k
  fin_cases k <;>
  simp [Fin.sum_univ_six, op_4491_partial_forty_one_suffices_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four] <;> norm_num

lemma op_4491_partial_forty_one_suffices_pos :
    ∀ j : Fin 40,
      (0 : ℝ) < ∑ k : Fin 6,
        (op_4491_partial_forty_one_suffices_C
          ⟨j.val % 6, Nat.mod_lt _ (by norm_num)⟩ k : ℝ) *
          ((op_4491_partial_forty_one_suffices_u j : ℤ) : ℝ) ^ (k.val) := by
  intro j
  fin_cases j <;>
  simp [Fin.sum_univ_six, op_4491_partial_forty_one_suffices_C,
    op_4491_partial_forty_one_suffices_u, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four] <;> norm_num

lemma op_4491_partial_forty_one_suffices_u_strict :
    ∀ i j : Fin 40, i < j →
      (op_4491_partial_forty_one_suffices_u i < op_4491_partial_forty_one_suffices_u j) := by
  decide

lemma op_4491_partial_forty_one_suffices_pow_cases (v : ℝ) (i : Fin 6) :
    Fin.cases (1 : ℝ) (fun k : Fin 5 => v ^ (k.val + 1)) i = v ^ i.val := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rw [Fin.cases_succ]; simp [Fin.val_succ]

lemma op_4491_partial_forty_one_suffices_sep {n : ℕ}
    (p : Fin n → (Fin 5 → ℝ)) (c : Fin 6 → (Fin 6 → ℝ))
    (hsum : ∀ t : Fin 6, ∑ i : Fin 6, c i t = 0)
    (hpos : ∀ j : Fin n,
      0 < ∑ i : Fin 6, c (⟨j.val % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) i *
        Fin.cases (1 : ℝ) (fun k : Fin 5 => p j k) i) :
    ¬ (⋂ (i : Fin 6), convexHull ℝ (p '' { j : Fin n | j.val % 6 = i.val })).Nonempty := by
  intro ⟨x, hx⟩
  have hlin : ∀ i : Fin 6, IsLinearMap ℝ (fun y : Fin 5 → ℝ => ∑ k : Fin 5, c i k.succ * y k) := by
    intro i
    refine ⟨fun a b => ?_, fun r a => ?_⟩
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_left_comm]
  have hconv : ∀ i : Fin 6,
      Convex ℝ { y : Fin 5 → ℝ | -(c i 0) < ∑ k : Fin 5, c i k.succ * y k } := by
    intro i
    simpa using convex_halfSpace_gt (hlin i) (-(c i 0))
  have hxi : ∀ i : Fin 6, 0 < c i 0 + ∑ k : Fin 5, c i k.succ * x k := by
    intro i
    have hmem : x ∈ convexHull ℝ (p '' { j : Fin n | j.val % 6 = i.val }) :=
      Set.mem_iInter.mp hx i
    have hsub : p '' { j : Fin n | j.val % 6 = i.val } ⊆
        { y : Fin 5 → ℝ | -(c i 0) < ∑ k : Fin 5, c i k.succ * y k } := by
      rintro y ⟨j, hj, rfl⟩
      have hi : (⟨j.val % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = i := by
        ext; exact hj
      have hp := hpos j
      rw [hi, Fin.sum_univ_succ] at hp
      simp only [Fin.cases_zero, Fin.cases_succ, mul_one] at hp
      simp only [Set.mem_ofPred_eq]
      linarith
    have h2 : -(c i 0) < ∑ k : Fin 5, c i k.succ * x k := by
      have := convexHull_min hsub (hconv i) hmem
      simpa using this
    linarith
  have hzero : ∑ i : Fin 6, (c i 0 + ∑ k : Fin 5, c i k.succ * x k) = 0 := by
    rw [Finset.sum_add_distrib]
    have h0 : ∑ i : Fin 6, c i 0 = 0 := hsum 0
    have hks : (∑ i : Fin 6, ∑ k : Fin 5, c i k.succ * x k)
        = ∑ k : Fin 5, (∑ i : Fin 6, c i k.succ) * x k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
    rw [hks, h0]
    have hks0 : ∀ k : Fin 5, (∑ i : Fin 6, c i k.succ) = 0 := by
      intro k; simpa using hsum k.succ
    simp [hks0]
  have hpossum : 0 < ∑ i : Fin 6, (c i 0 + ∑ k : Fin 5, c i k.succ * x k) :=
    Finset.sum_pos (fun i _ => hxi i) Finset.univ_nonempty
  linarith

def op_4491_partial_forty_one_suffices_p40 : Fin 40 → (Fin 5 → ℝ) :=
  fun j k => ((op_4491_partial_forty_one_suffices_u j : ℤ) : ℝ) ^ (k.val + 1)

lemma op_4491_partial_forty_one_suffices_hom40 :
    OrderTypeHomogeneous6 40 op_4491_partial_forty_one_suffices_p40 := by
  left
  intro f
  let v : Fin 6 → ℝ := fun j => ((op_4491_partial_forty_one_suffices_u (f j) : ℤ) : ℝ)
  have hM : (fun (i : Fin 6) (j : Fin 6) =>
      Fin.cases (1 : ℝ) (fun (k : Fin 5) =>
        op_4491_partial_forty_one_suffices_p40 (f j) k) i)
        = Matrix.transpose (Matrix.vandermonde v) := by
    ext i j
    simp only [op_4491_partial_forty_one_suffices_p40, Matrix.transpose_apply,
      Matrix.vandermonde_apply, v]
    exact op_4491_partial_forty_one_suffices_pow_cases _ i
  rw [hM, Matrix.det_transpose, Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hfij : f i < f j := f.strictMono hij
  have hlt : op_4491_partial_forty_one_suffices_u (f i) <
      op_4491_partial_forty_one_suffices_u (f j) :=
    op_4491_partial_forty_one_suffices_u_strict _ _ hfij
  have hltR : ((op_4491_partial_forty_one_suffices_u (f i) : ℤ) : ℝ) <
      ((op_4491_partial_forty_one_suffices_u (f j) : ℤ) : ℝ) := by exact_mod_cast hlt
  simp only [v]
  linarith

lemma op_4491_partial_forty_one_suffices_not_intersect40 :
    ¬ AlternatingSixHullsIntersect 40 op_4491_partial_forty_one_suffices_p40 := by
  refine op_4491_partial_forty_one_suffices_sep
    op_4491_partial_forty_one_suffices_p40
    (fun i k => (op_4491_partial_forty_one_suffices_C i k : ℝ)) ?_ ?_
  · intro t
    simpa using op_4491_partial_forty_one_suffices_colsum t
  · intro j
    have h := op_4491_partial_forty_one_suffices_pos j
    have hfun : (fun i : Fin 6 =>
        (op_4491_partial_forty_one_suffices_C
          ⟨j.val % 6, Nat.mod_lt _ (by norm_num)⟩ i : ℝ) *
        Fin.cases (1 : ℝ) (fun k : Fin 5 =>
          op_4491_partial_forty_one_suffices_p40 j k) i)
        = (fun i : Fin 6 =>
          (op_4491_partial_forty_one_suffices_C
            ⟨j.val % 6, Nat.mod_lt _ (by norm_num)⟩ i : ℝ) *
          ((op_4491_partial_forty_one_suffices_u j : ℤ) : ℝ) ^ (i.val)) := by
      funext i
      exact congrArg _ (op_4491_partial_forty_one_suffices_pow_cases _ i)
    rw [hfun]
    exact h

lemma op_4491_partial_forty_one_suffices_not_mem_of_le {n : ℕ} (hn : n ≤ 40) :
    n ∉ { n : ℕ | ∀ (p : Fin n → (Fin 5 → ℝ)),
      OrderTypeHomogeneous6 n p → AlternatingSixHullsIntersect n p } := by
  intro hS
  let q : Fin n → (Fin 5 → ℝ) := fun j k =>
    op_4491_partial_forty_one_suffices_p40 (Fin.castLE hn j) k
  have hhom : OrderTypeHomogeneous6 n q := by
    rcases op_4491_partial_forty_one_suffices_hom40 with hpos | hneg
    · left
      intro f
      exact hpos (f.comp (Fin.castLEOrderEmb hn))
    · right
      intro f
      exact hneg (f.comp (Fin.castLEOrderEmb hn))
  have hq := hS q hhom
  rcases hq with ⟨x, hx⟩
  apply op_4491_partial_forty_one_suffices_not_intersect40
  refine ⟨x, ?_⟩
  rw [Set.mem_iInter] at hx ⊢
  intro i
  have hsub : q '' { j : Fin n | j.val % 6 = i.val } ⊆
      op_4491_partial_forty_one_suffices_p40 '' { j : Fin 40 | j.val % 6 = i.val } := by
    rintro y ⟨j, hj, rfl⟩
    refine ⟨Fin.castLE hn j, ?_, rfl⟩
    change (Fin.castLE hn j).val % 6 = i.val
    rw [Fin.val_castLE]
    exact hj
  exact convexHull_mono hsub (hx i)

/-- Equivalence between 41 points guaranteeing intersection and c_0(5,6) = 41. -/
theorem op_4491_partial_forty_one_suffices :
  (∀ (p : Fin 41 → (Fin 5 → ℝ)),
    ((∀ f : Fin 6 ↪o Fin 41, (0 : ℝ) < Matrix.det (fun (i : Fin 6) (j : Fin 6) ↦ Fin.cases (1 : ℝ) (fun (k : Fin 5) ↦ p (f j) k) i)) ∨
     (∀ f : Fin 6 ↪o Fin 41, Matrix.det (fun (i : Fin 6) (j : Fin 6) ↦ Fin.cases (1 : ℝ) (fun (k : Fin 5) ↦ p (f j) k) i) < (0 : ℝ))) →
    (⋂ (i : Fin 6), convexHull ℝ (p '' { j : Fin 41 | j.val % 6 = i.val })).Nonempty) ↔
  IsLeast { n : ℕ |
    ∀ (p : Fin n → (Fin 5 → ℝ)),
      ((∀ f : Fin 6 ↪o Fin n, (0 : ℝ) < Matrix.det (fun (i : Fin 6) (j : Fin 6) ↦ Fin.cases (1 : ℝ) (fun (k : Fin 5) ↦ p (f j) k) i)) ∨
       (∀ f : Fin 6 ↪o Fin n, Matrix.det (fun (i : Fin 6) (j : Fin 6) ↦ Fin.cases (1 : ℝ) (fun (k : Fin 5) ↦ p (f j) k) i) < (0 : ℝ))) →
      (⋂ (i : Fin 6), convexHull ℝ (p '' { j : Fin n | j.val % 6 = i.val })).Nonempty } 41 := by
  constructor
  · intro h41
    refine ⟨?_, ?_⟩
    · simpa [OrderTypeHomogeneous6, AlternatingSixHullsIntersect] using h41
    · intro n hn
      by_contra h
      exact op_4491_partial_forty_one_suffices_not_mem_of_le (by omega) hn
  · intro h
    simpa [OrderTypeHomogeneous6, AlternatingSixHullsIntersect] using h.1
