import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchSymmetry
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ordinal_ef1_batch_rotation_tests

Topic: fair_division   Node: 70f970e81e0f

Provenance: helper lemma. OP-4259, IN-2622. Step toward the sharp lower bound for the proposed lottery problem from the owner-change metric of arXiv:2612.18859. See the witness construction in experiment 76377 and state/campaigns/ordinal_ef1_batch_recourse_sqrt_law/session1.md.

Assume a rank-word law p gives a batch rule with budget h and cost R. Take up to h pairwise disjoint closed intervals of ranks [d,r(d)] indexed by their left endpoints. Rotating them all one rank to the left gives a neighbor σ of the identity with each left endpoint moved to r(d) and each other interval member moved back one place. Outside ranks are fixed. For every family of comparisons of two goods whose endpoint sets are disjoint between different comparisons, the sum of the absolute changes in their same-owner probabilities is at most R.
-/

open Finset
set_option maxHeartbeats 1400000

theorem ordinal_ef1_batch_forward_rotations {h m : ℕ}
    (D : Finset (Fin m)) (r : Fin m → Fin m) (size : D.card ≤ h)
    (nonempty : ∀ d ∈ D, d ≤ r d)
    (sep : ∀ d ∈ D, ∀ e ∈ D, d < e → r d < e) :
    ∃ σ : Equiv.Perm (Fin m), ordinal_ef1_batch_neighbors h 1 σ ∧
      (∀ d ∈ D, σ.symm d = r d) ∧
      (∀ d ∈ D, ∀ x, d < x → x ≤ r d → (σ.symm x).val + 1 = x.val) ∧
      ∀ x, (∀ d ∈ D, x < d ∨ r d < x) → σ.symm x = x := by
  classical
  let C := fun x : Fin m => ∃ d ∈ D, d < x ∧ x ≤ r d
  let f (x : Fin m) : Fin m :=
    if x ∈ D then r x else
      if C x then ⟨x.val-1,lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩ else x
  have moved (d) (hd : d ∈ D) : f d = r d := by simp [f,hd]
  have back (d) (hd : d ∈ D) (x) (a : d < x) (b : x ≤ r d) :
      (f x).val + 1 = x.val := by
    have nx : x ∉ D := fun u => b.not_gt (sep d hd x u a)
    have c : C x := ⟨d,hd,a,b⟩
    simp only [f,if_neg nx,if_pos c]
    omega
  have fixed (x) (a : ∀ d ∈ D, x < d ∨ r d < x) : f x = x := by
    have nx : x ∉ D := by
      intro e
      exact (a x e).elim (lt_irrefl _) (nonempty x e).not_gt
    have c : ¬ C x := by
      rintro ⟨d,hd,l,u⟩
      exact (a d hd).elim l.asymm u.not_gt
    simp [f,nx,c]
  have onto : Function.Surjective f := by
    intro y
    by_cases a : ∀ d ∈ D, y < d ∨ r d < y
    · exact ⟨y,fixed y a⟩
    push Not at a
    obtain ⟨d,hd,l,u⟩ := a
    rcases u.eq_or_lt with e|e
    · exact ⟨d,(moved d hd).trans e.symm⟩
    let x : Fin m := ⟨y.val+1,by omega⟩
    have hx : x.val = y.val+1 := rfl
    have q := back d hd x (by omega) (by omega)
    exact ⟨x,Fin.ext (by omega)⟩
  have bij := Finite.surjective_iff_bijective.mp onto
  have near (x) (hx : x ∉ D) : (f x).val ≤ x.val ∧ x.val ≤ (f x).val+1 := by
    simp only [f,if_neg hx]
    split <;> simp <;> omega
  have inc (x) (hx : x ∉ D) (y) (hy : y ∉ D) (e : x < y) : f x < f y := by
    apply lt_of_le_of_ne _ (fun p => e.ne (bij.1 p))
    have := (near x hx).1
    have := (near y hy).2
    omega
  refine ⟨(Equiv.ofBijective f bij).symm,⟨D,size,?_⟩,moved,back,fixed⟩
  intro x hx y hy
  change x < y ↔ f x < f y
  refine ⟨inc x hx y hy,fun h => lt_of_not_ge ?_⟩
  rintro u
  rcases u.eq_or_lt with e|e
  · exact h.ne (congrArg f e.symm)
  exact h.asymm (inc y hy x hx e)

namespace BatchComparisons

abbrev A (m : ℕ) := Fin m → Fin 2

def test {m : ℕ} (x y : Fin m) (a : A m) : ℝ := if a x = a y then 1 else 0

lemma pointwise {m : ℕ} {ι : Type} [Fintype ι] (x y : ι → Fin m)
    (dis : Pairwise fun i j => x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j)
    (a b : A m) :
    (∑ i, |test (x i) (y i) a - test (x i) (y i) b|) ≤ (allocation_dist a b:ℝ) := by
  classical
  let g := fun i => if a (x i) = b (x i) then y i else x i
  have bound (i) : |test (x i) (y i) a - test (x i) (y i) b| ≤
      if a (g i) ≠ b (g i) then (1:ℝ) else 0 := by
    by_cases h : a (g i) = b (g i)
    · have sx : a (x i) = b (x i) := by
        by_contra e
        exact e (by simpa [g,e] using h)
      have sy : a (y i) = b (y i) := by simpa [g,sx] using h
      simp [test,h,sx,sy]
    rw [if_pos h]
    unfold test
    split_ifs <;> norm_num
  apply le_trans (sum_le_sum (s:=univ) (fun i _ => bound i))
  rw [sum_boole,allocation_dist,hammingDist]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn g
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ j _ h
    by_contra ne
    obtain ⟨xx,xy,yx,yy⟩ := dis ne
    unfold g at h
    split_ifs at h <;> contradiction

lemma charge {m h : ℕ} {R : ℝ} (p : A m → ℝ)
    (rule : ordinal_ef1_batch_rule h R (fun π a => p (a ∘ π)))
    (σ : Equiv.Perm (Fin m)) (near : ordinal_ef1_batch_neighbors h 1 σ)
    {ι : Type} [Fintype ι] (x y : ι → Fin m)
    (dis : Pairwise fun i j => x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j) :
    (∑ i, |(∑ a, p a * test (x i) (y i) a) -
          (∑ a, p a * test (σ.symm (x i)) (σ.symm (y i)) a)|) ≤ R := by
  classical
  obtain ⟨γ,nn,row,col,cost⟩ := rule.2 1 σ near
  let T (i) := test (x i) (y i)
  have left (i) : (∑ a, p a * T i a) = ∑ a, ∑ b, γ a b * T i a := by
    apply sum_congr rfl
    intro a _
    rw [←sum_mul,row]
    rfl
  have right (i) : (∑ a, p a * test (σ.symm (x i)) (σ.symm (y i)) a) =
      ∑ a, ∑ b, γ a b * T i b := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun a b => γ a b * T i b)]
    simp_rw [←sum_mul,col]
    refine Fintype.sum_equiv (NeutralPairs.move σ) _ _ ?_
    intro a
    have eq : (NeutralPairs.move σ a) ∘ σ = a := by ext; simp [NeutralPairs.move]
    rw [eq]
    rfl
  have each (i) : |(∑ a, p a * T i a) -
          (∑ a, p a * test (σ.symm (x i)) (σ.symm (y i)) a)| ≤
      ∑ a, ∑ b, γ a b * |T i a - T i b| := by
    rw [left,right,←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro a _
    rw [←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro b _
    rw [←mul_sub,abs_mul,abs_of_nonneg (nn a b)]
  refine (sum_le_sum (s:=univ) (fun i _ => each i)).trans (le_trans ?_ cost)
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (pointwise x y dis a b) (nn a b)

end BatchComparisons

theorem ordinal_ef1_batch_rotation_tests {h m : ℕ} {R : ℝ}
    (p : (Fin m → Fin 2) → ℝ)
    (rule : ordinal_ef1_batch_rule h R (fun π a => p (a ∘ π)))
    (D : Finset (Fin m)) (r : Fin m → Fin m) (size : D.card ≤ h)
    (nonempty : ∀ d ∈ D, d ≤ r d)
    (sep : ∀ d ∈ D, ∀ e ∈ D, d < e → r d < e) :
    ∃ σ : Equiv.Perm (Fin m), ordinal_ef1_batch_neighbors h 1 σ ∧
      (∀ d ∈ D, σ.symm d = r d) ∧
      (∀ d ∈ D, ∀ x, d < x → x ≤ r d → (σ.symm x).val + 1 = x.val) ∧
      (∀ x, (∀ d ∈ D, x < d ∨ r d < x) → σ.symm x = x) ∧
      ∀ (ι : Type) [Fintype ι] (x y : ι → Fin m),
        (Pairwise fun i j => x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j) →
        (∑ i, |(∑ a, p a * (if a (x i) = a (y i) then (1:ℝ) else 0)) -
          (∑ a, p a * (if a (σ.symm (x i)) = a (σ.symm (y i)) then (1:ℝ) else 0))|) ≤ R := by
  obtain ⟨σ,near,a,b,c⟩ := ordinal_ef1_batch_forward_rotations D r size nonempty sep
  exact ⟨σ,near,a,b,c,fun _ _ x y dis => BatchComparisons.charge p rule σ near x y dis⟩
