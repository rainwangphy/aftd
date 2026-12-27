import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseShiftedPair
import AFTD.Kb.Tcs.PrefixTwoSparseGeometricImageSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# prefix_two_sparse_normalized_dyadic_two

Topic: combinatorics   Node: e82cc2d01d9b

Provenance: original. Related work: OP-4561, IN-2963. Compare https://arxiv.org/pdf/2612.08645 conjecture 2 and §6. Improves the bound 3 in prefix_two_sparse_normalized_powers_of_two. Uses the isolated double step signing lemma and the geometric sum over distinct magnitudes.

For all natural numbers d and n and every sequence of n real d-dimensional vectors with ℓ₁ norm at most one and at most two nonzero coordinates in each vector, assume every entry is zero or has absolute value (1/2)^j for some nonnegative integer j. There is one choice of signs in {1,−1} on the vectors for which the absolute value of each coordinate of every signed prefix through any vector is at most two.
-/

open Finset

set_option maxHeartbeats 2000000

theorem prefix_two_sparse_normalized_dyadic_two {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hn : ∀ t, ∑ i, |v t i| ≤ 1)
    (hw : ∀ t i, v t i = 0 ∨ ∃ j : ℕ, |v t i| = (1/2:ℝ)^j)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ ε : Fin n → ℝ, (∀ t, ε t = 1 ∨ ε t = -1) ∧
      ∀ (k : Fin n) (i : Fin d), |∑ t ∈ Finset.univ.filter (fun t => t ≤ k), ε t * v t i| ≤ 2 := by
  classical
  let u (t : Fin n) (i : Fin d) := if |v t i| = 1 then (1:ℝ) else 2*|v t i|
  have pos (t i) : 0 ≤ u t i := by unfold u; split <;> positivity
  have pow (t i) : u t i = 0 ∨ ∃ j : ℕ, |u t i| = (1/2:ℝ)^j := by
    rw [abs_of_nonneg (pos t i)]
    by_cases h : |v t i| = 1
    · exact Or.inr ⟨0,by simp [u,h]⟩
    rcases hw t i with e|⟨j,e⟩
    · left; simp [u,e]
    cases j with
    | zero => exact (h (by simpa using e)).elim
    | succ j =>
      refine Or.inr ⟨j,?_⟩
      unfold u
      rw [if_neg h,e,pow_succ]
      ring
  let a (t : Fin n) (i : Fin d) : ℤ :=
    if v t i = 0 then 0 else
      (if v t i < 0 then -1 else 1) * (if |v t i| = 1 then 2 else 1)
  have ha (t i) : |a t i| ≤ 2 ∧ (a t i ≠ 0 → v t i ≠ 0) ∧
      (|a t i| = 2 → |v t i| = 1) ∧ (a t i : ℝ) * u t i = 2 * v t i := by
    by_cases z : v t i = 0
    · simp [a,z]
    unfold a u
    rw [if_neg z]
    rcases lt_or_gt_of_ne z with h|h
    · rw [if_pos h]
      by_cases e : |v t i| = 1
      · have eq : v t i = -1 := by rw [abs_of_neg h] at e; linarith
        rw [eq]
        norm_num
      norm_num [e,z,abs_of_neg h,show -v t i ≠ 1 by rwa [abs_of_neg h] at e]
    rw [if_neg h.not_gt]
    by_cases e : |v t i| = 1
    · rw [abs_of_pos h] at e
      rw [e]
      norm_num
    rw [abs_of_pos h] at e
    norm_num [e,z,abs_of_pos h]
  let W := univ.image (fun p : Fin n × Fin d => u p.1 p.2)
  let D := Fintype.card (Fin d × ↥W)
  let p : (Fin d × ↥W) ≃ Fin D := Fintype.equivFin _
  let lab (t : Fin n) (i : Fin d) := p (i,⟨u t i,mem_image.mpr ⟨(t,i),mem_univ _,rfl⟩⟩)
  let V (t : Fin n) (j : Fin D) := if u t (p.symm j).1 = (p.symm j).2.val
    then a t (p.symm j).1 else 0
  have rep (t j) (h : V t j ≠ 0) :
      lab t (p.symm j).1 = j ∧ V t j = a t (p.symm j).1 ∧ v t (p.symm j).1 ≠ 0 := by
    have e : u t (p.symm j).1 = (p.symm j).2.val := by
      by_contra f
      simp [V,f] at h
    have eq : V t j = a t (p.symm j).1 := if_pos e
    refine ⟨?_,eq,(ha _ _).2.1 (by rwa [← eq])⟩
    apply p.symm.injective
    simp only [lab,Equiv.symm_apply_apply]
    exact Prod.ext rfl (Subtype.ext e)
  have sm (t) : (univ.filter (fun j => V t j ≠ 0)).card ≤ 2 := by
    apply le_trans _ (hs t)
    apply card_le_card_of_injOn (fun j => (p.symm j).1)
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(rep t j (mem_filter.mp hj).2).2.2⟩
    intro j hj l hl e
    exact ((rep t j (mem_filter.mp hj).2).1.symm).trans
      ((congrArg (lab t) e).trans (rep t l (mem_filter.mp hl).2).1)
  have db (t i j) (hi : |V t i| = 2) (hj : V t j ≠ 0) : i = j := by
    obtain ⟨x,hx,_⟩ := rep t i (by (simp only [abs_eq_max_neg] at *; omega))
    obtain ⟨y,_,hy⟩ := rep t j hj
    rw [hx] at hi
    have hu := (ha _ _).2.2.1 hi
    by_cases e : (p.symm i).1 = (p.symm j).1
    · exact x.symm.trans ((congrArg (lab t) e).trans y)
    have hsum := sum_le_sum_of_subset_of_nonneg
      (s := ({(p.symm i).1,(p.symm j).1} : Finset (Fin d))) (t := univ)
      (f := fun r => |v t r|) (subset_univ _) (fun _ _ _ => abs_nonneg _)
    rw [sum_pair e,hu] at hsum
    linarith [hn t,abs_pos.mpr hy]
  have lim (t j) : |V t j| ≤ 2 := by
    unfold V
    split
    · exact (ha _ _).1
    norm_num
  obtain ⟨s,hsg,hb⟩ := prefix_two_sparse_shifted_pair V lim sm db
  refine ⟨fun t => (s t : ℝ),fun t => by rcases hsg t with h|h <;> simp [h],?_⟩
  intro k i
  let F := fun t => u t i
  let S := univ.image F
  have sub : ∀ t ∈ univ, F t ∈ S := fun t ht => mem_image_of_mem F ht
  have bd : ∑ x ∈ S, x ≤ 2 := by
    have h := prefix_two_sparse_geometric_image_sum u pow i
    simp_rw [abs_of_nonneg (pos _ _)] at h
    exact h
  rw [sum_filter,← sum_fiberwise_of_maps_to sub
    (fun t => if t ≤ k then (s t : ℝ) * v t i else 0)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans bd)
  intro w hw'
  obtain ⟨r,_,rfl⟩ := mem_image.mp hw'
  let j := lab r i
  have hj : (p.symm j).1 = i := by simp [j,lab]
  have hj' : (p.symm j).2.val = F r := by simp [j,lab,F]
  have he : (∑ t ∈ univ.filter (fun t => F t = F r),
        if t ≤ k then (s t : ℝ) * v t i else 0) =
      ((∑ t : Fin n, if t.val < k.val+1 then s t * V t j else 0 : ℤ) : ℝ) * (F r / 2) := by
    rw [sum_filter,Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro t _
    by_cases ht : t ≤ k
    · have ht' : t.val < k.val+1 := Nat.lt_succ_of_le ht
      rw [if_pos ht,if_pos ht',Int.cast_mul]
      simp only [V,hj,hj']
      by_cases eq : F t = F r
      · rw [if_pos eq,if_pos (show u t i = F r from eq),← eq]
        dsimp [F]
        linear_combination -(s t : ℝ) / 2 * (ha t i).2.2.2
      simp [if_neg eq, if_neg (show u t i ≠ F r from eq)]
    have ht' : ¬ t.val < k.val+1 := by omega
    simp [ht,ht']
  have nn : 0 ≤ F r := pos r i
  rw [he,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ F r/2 by positivity)]
  have hh : |((∑ t : Fin n, if t.val < k.val+1 then s t * V t j else 0 : ℤ) : ℝ)| ≤ 2 := by
    exact_mod_cast hb j (k.val+1)
  exact (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ F r/2)).trans (by linarith)
